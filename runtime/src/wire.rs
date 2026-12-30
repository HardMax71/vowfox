//! JSON objects in a plan or request must be unambiguous. Serde's derived
//! structs reject duplicate fields. Extend that rule to dynamic field names.
use serde::{
    Deserialize, Deserializer,
    de::{Error, MapAccess, Visitor},
};
use std::{collections::BTreeMap, fmt, marker::PhantomData, ops::Deref};

pub struct Unique<T>(pub BTreeMap<String, T>);

impl<T> Deref for Unique<T> {
    type Target = BTreeMap<String, T>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<T> Default for Unique<T> {
    fn default() -> Self {
        Unique(BTreeMap::new())
    }
}

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Unique<T> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Object<T>(PhantomData<T>);
        impl<'de, T: Deserialize<'de>> Visitor<'de> for Object<T> {
            type Value = Unique<T>;
            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("object")
            }
            fn visit_map<M: MapAccess<'de>>(self, mut m: M) -> Result<Self::Value, M::Error> {
                let mut out = BTreeMap::new();
                while let Some((name, item)) = m.next_entry::<String, T>()? {
                    if out.insert(name, item).is_some() {
                        return Err(M::Error::custom("duplicate object member"));
                    }
                }
                Ok(Unique(out))
            }
        }
        d.deserialize_map(Object(PhantomData))
    }
}

// Derived structs can also deserialize positional sequences. The public
// protocol only accepts object-shaped envelopes, even for nested records.
pub struct Object<T>(pub T);

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Object<T> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct ObjectOnly<T>(PhantomData<T>);
        impl<'de, T: Deserialize<'de>> Visitor<'de> for ObjectOnly<T> {
            type Value = Object<T>;
            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("object")
            }
            fn visit_map<M: MapAccess<'de>>(self, m: M) -> Result<Self::Value, M::Error> {
                T::deserialize(serde::de::value::MapAccessDeserializer::new(m)).map(Object)
            }
        }
        d.deserialize_map(ObjectOnly(PhantomData))
    }
}

pub fn object<'a, T: Deserialize<'a>>(bytes: &'a [u8]) -> Result<T, String> {
    let Object(value) = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
    Ok(value)
}
