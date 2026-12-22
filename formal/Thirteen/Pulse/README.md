# Periodic forcing with prescribed displacement signs

The theorem [Thirteen.realize_pulses](Main.lean) turns a nonempty
sequence of regular scalar motions with alternating displacement
signs into the traces specified in [Forcing](../Forcing.lean).
It gives solutions for every input between the extreme samples,
a common upper bound, strict order of the final values, and
the alternating signs after one complete revolution.

This step uses pulses with angular period $\pi$, so each
motion is executed twice in a full turn. Each pulse is
normalized to mass one on its assigned slot. The first
pass approximates the specified motions on the samples.
Ordering shows that the second pass moves every sample
farther in the same direction whenever the first pass
has nonzero displacement.

## Estimates and dependencies

* [Global](Global.lean) uses Picard–Lindelöf existence
  on a larger time interval and backward uniqueness
  to establish strict ordering. [Speed](Speed.lean)
  bounds the regularized stage velocities globally.
* [Kernel](Kernel.lean) constructs the unit-mass clock.
  [Schedule](Schedule.lean) bounds the sum of all
  other terms on a stage's own slot by $K\varepsilon$.
  The angular denominators are
  $\varepsilon^4+\sin^2(\omega t-\phi_j)$.
* [Deviation](Deviation.lean) compares the regularized
  and original velocities along a regular flight,
  allowing a small error in both the parameter and state.
* [Barrier](Barrier.lean) bounds the difference by
  $(|D(0)|+\varepsilon)\exp((2K+1)(t+P(t)))$,
  where $P$ is the increasing unit-mass clock.
  Only estimates within a fixed neighborhood of the
  flight are needed. [Slot](Slot.lean) applies the
  bound successively to every slot.
* [Main](Main.lean) uses finitely many sample limits
  to choose one common forcing, then proves the
  second-pass claim and the common upper bound.

See the [rebuild instructions](../../README.md) for the complete project.

The forcing theorem does not use differentiability of
the return map or claim that the sampled signs alone
force hyperbolicity.
