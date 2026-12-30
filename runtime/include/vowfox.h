#ifndef VOWFOX_H
#define VOWFOX_H
#ifdef __cplusplus
extern "C" {
#endif

typedef struct Vowfox Vowfox;
/* NUL-terminated UTF-8. One local worker per handle. Returns NULL on startup failure. */
Vowfox *vowfox_open(const char *executable, const char *bundle);
/* Recheck the plan and source certificate with Lean at startup. All three
   paths are required. No handle is returned on missing or stale evidence. */
Vowfox *vowfox_open_verified(const char *executable, const char *bundle, const char *proof);
/* Pass one JSON line without the line terminator. Use one caller per handle.
   Copy the borrowed reply before the next call or close. Do not free it or
   pass it directly as input. A JSON error is a reply. On NULL, close the handle. */
const char *vowfox_decide(Vowfox *, const char *request);
void vowfox_close(Vowfox *);

#ifdef __cplusplus
}
#endif
#endif
