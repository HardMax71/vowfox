from werkzeug.exceptions import NotFound
from whitenoise import WhiteNoise

from website.playground import ROOT
from website.playground import with_api

site = WhiteNoise(NotFound(), root=ROOT / "target/site", index_file=True)
application = with_api(site)
