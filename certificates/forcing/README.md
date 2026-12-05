# Forcing

`./run.sh all` regenerates the model, nodal batches and two envelopes. `./run.sh prepare` checks the model alone. Use `./run.sh span 0 2` for a nodal slice, or `./run.sh envelope integral` and `./run.sh envelope derivative` for the complete envelope covers. `./run.sh verify` repeats the reduction on the complete local record set. The full run ends with:

```text
PASS quarterNodes
PASS physicalNodes
PASS integralEnvelope
PASS derivativeEnvelope
```
