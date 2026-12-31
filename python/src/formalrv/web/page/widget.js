// The notebook's side of the Explorer: the page in a frame, and its messages passed to Python and back.
function render({ model, el }) {
  el.innerHTML = model.get("frame");
  const page = el.firstElementChild;
  const forward = (event) => {
    if (event.source === page.contentWindow && event.data?.request) model.send(event.data);
  };
  const answer = (message) => page.contentWindow?.postMessage(message, "*");
  addEventListener("message", forward);
  model.on("msg:custom", answer);
  return () => {
    removeEventListener("message", forward);
    model.off("msg:custom", answer);
  };
}
export default { render };
