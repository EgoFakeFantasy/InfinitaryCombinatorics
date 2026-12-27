import Formalizations.MeetingMADAdditive.Presentation
import Formalizations.MeetingMADAdditive.FiniteMax
import Formalizations.MeetingMADAdditive.FragmentedBorel
import Formalizations.MeetingMADAdditive.GradualDichotomy

/-!
# Exact additive fragmented ideal dichotomy

For an arbitrary proper ideal of uniformly bounded finite-row sums of
nonnegative weights, either it reduces to the literal ED_fin ideal or
a strictly positive proper tall native summable ideal reduces to it.
The alternatives exclude each other. Includes the ordinary partition
of naturals presentation and pure MAD reduction transfers. Actual
finite-row submeasures admit a closed-cap F-sigma code; the gradually
fragmented tall case yields a literal proper tall summable subideal,
while the nontall case reduces to Fin and hence ED_fin. The additive
classification includes every fixed finite maximum of point-sum norms.
-/