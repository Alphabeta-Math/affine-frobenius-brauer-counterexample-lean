# Concrete-tail source inspection

Read-only source snapshots: DirectTail `ee44b7b43be0998d3d727bbc8efc1007c8de91e825a60d1ab07d75d06c39c71e`,
ExactInstanceTail `6495db7491d12c7e58a6c193ae7405d232422b8cc4a592c1c6701fafa9b683ed`,
CheckConcreteArguments `ec213b0b4885066806142756dd3fd235dfd2fef44d140d00e015a3290fcb1571`.
The retired worker is durably archived under proof-main-cb1b637d-6657-4952-9727-4e8c2ca383b3.

No confirmed supplier/argument mismatch was found. ExactInstanceTail correctly
gets the five arguments of the actual `F` type (K,A,Field,Ring,Algebra) and appends
F/purity and the helpers' explicit argument vectors in the expected order. This
is preferable to assuming independently inferred concrete dictionary diamonds
are computationally cheap. The full bases, star/trace/grading equalities and
actual AdmissibleUndottedBubbleVanishes supplier stay intact.

The old diagnostic measured actual result depth255 versus expected0. Depth0
alone does not classify the expected expression: it may be a fvar or an assigned
or unassigned mvar. Its kind and instantiated form must be observed before
claiming an unification defect. No such mismatch was inferred from the depth.

One concrete faithful staging route was implemented: introduce only the public
representativeFamilyType and witnessStatement lets, prove a generic local factory
returning that exact witnessStatement head while K/A/dictionaries stay abstract,
and then introduce concrete C[S3] data and specialize the factory with instances
read from F.type. This is the frozen28210b55 candidate. It passed generic factory
elaboration and concrete goal assignment with depths16/17, but the600 run ended
without AX/export. See result.md for the exact limits; no complete proof claim.
