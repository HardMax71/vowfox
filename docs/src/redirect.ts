const target = document.querySelector<HTMLAnchorElement>("a")
if (target) location.replace(target.pathname + location.search + location.hash)
