import { defineRouteMiddleware } from "@astrojs/starlight/route-data"

// Starlight draws the phone menu only on pages with a sidebar. site.css hides the column itself on wide pages.
export const onRequest = defineRouteMiddleware(({ locals }) => {
  locals.starlightRoute.hasSidebar = true
})
