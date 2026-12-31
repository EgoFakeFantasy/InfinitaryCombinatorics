import Formalizations.CHBracket.WitnessedHull
import Formalizations.CHBracket.Weave
import Formalizations.CHBracket.TwoCritical
import Formalizations.CHBracket.ProductPower

/-!
# The forcing index is exactly the initial segment below j(κ)

The germ construction used in the Boolean algebra calculations has
neither extra stages nor missing stages. The first nonconstant germ
is κ, and the tail starts there. Values at the diagonal and the two
projections into the product are computed on the same representatives.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

open InternalPower
namespace Realized
variable (P : Realized κ)

def rep (x : P.hull.W) : P.S.T :=
  ⟨fun i => DefRel.input P.S.k (P.hull.component i x),P.hull.component_mem x⟩

def stage (x : P.hull.W) := P.S.collapse (P.rep x)

theorem inside (x : P.hull.W) : P.stage x ∈ P.S.j (K κ) :=
  (P.S.below_base _).mpr (Eventually.of_forall fun _ => entry _)

theorem form_at (f : Stage κ → Stage κ) (h : f ∈ P.hull.S) :
    P.stage (P.hull.form f h) =
      P.S.collapse ⟨fun i => DefRel.input P.S.k (f i),h⟩ :=
  P.S.congruent ((P.hull.proj_form f h).mono fun _ e => congrArg (DefRel.input P.S.k) e)

theorem stage_onto {z : Z} (m : z ∈ P.S.j (K κ)) : ∃ x, P.stage x = z := by
  obtain ⟨a,rfl⟩ := P.S.elems.mp (World.down (P.S.maps P.S.k) m)
  obtain ⟨f,h,e⟩ := P.S.old_graph m
  refine ⟨P.hull.form f h,(P.form_at f h).trans ?_⟩
  exact P.S.congruent (e.mono fun _ q => Subtype.ext q.symm)

theorem stage_lt (x y : P.hull.W) : P.stage x ∈ P.stage y ↔ x < y := by
  rw [stage,stage,P.S.collapse_mem]
  have d : P.S.pred (P.rep x) (P.rep y) ↔
      ∀ᶠ i in P.hull.U, P.hull.component i x < P.hull.component i y :=
    eventually_congr (Eventually.of_forall fun _ => idx_lt _ _)
  rw [d,← P.hull.form_lt (a := P.hull.component_mem x) (b := P.hull.component_mem y),
    P.hull.of_component,P.hull.of_component]

theorem stage_injective : Function.Injective P.stage := by
  intro x y h
  rcases lt_trichotomy x y with t|t|t
  · have m := (P.stage_lt x y).mpr t
    rw [h] at m
    exact (ZFSet.mem_wf.irrefl.irrefl _ m).elim
  · exact t
  have m := (P.stage_lt y x).mpr t
  rw [h] at m
  exact (ZFSet.mem_wf.irrefl.irrefl _ m).elim

def stages : P.hull.W ≃ ↥(P.S.j (K κ)) :=
  Equiv.ofBijective (fun x => ⟨_,P.inside x⟩)
    ⟨fun _ _ e => P.stage_injective (congrArg Subtype.val e),fun z =>
      (P.stage_onto z.property).imp fun _ e => Subtype.ext e⟩

theorem old_stage (i : Stage κ) : P.stage (P.hull.diag i) = idx i :=
  (P.form_at _ (P.hull.const_mem i)).trans (P.S.at_point i)

theorem identity : P.stage (P.hull.form id P.hull.ident) = K κ :=
  (P.form_at _ P.hull.ident).trans P.S.diagonal

theorem first_stage : P.stage P.hull.first = K κ := by
  apply ZFSet.ext
  intro z
  rw [entries]
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := P.stage_onto (P.S.image_ordinal.isTransitive.subset_of_mem (P.inside _) h)
    obtain ⟨i,rfl⟩ := (P.hull.before_iff _).mp ((P.stage_lt _ _).mp h)
    exact ⟨i,(P.old_stage i).symm⟩
  rintro ⟨i,rfl⟩
  rw [← P.old_stage]
  exact (P.stage_lt _ _).mpr (P.hull.before i)

theorem first_eq_diagonal : P.hull.first = P.hull.form id P.hull.ident :=
  P.stage_injective (P.first_stage.trans P.identity.symm)

theorem tail (x : P.hull.W) : x ∈ Set.Ici P.hull.first ↔ P.stage x ∉ K κ := by
  rw [Set.mem_Ici,← not_lt,← P.stage_lt,P.first_stage]

theorem two_coordinates (x : P.hull.W) :
    P.S.twice P.listed (P.S.horizontal (P.rep x)) = P.stage x ∧
    P.S.twice P.listed (P.S.vertical (P.rep x)) = (P.S.sigmaMap P.listed).j (P.stage x) :=
  ⟨(P.S.on_first _ _).trans (P.S.factor_fixes _ (P.inside x)),P.S.on_second _ _⟩

end Realized
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
