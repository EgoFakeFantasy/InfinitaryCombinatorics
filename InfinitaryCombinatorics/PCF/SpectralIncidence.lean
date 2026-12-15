import InfinitaryCombinatorics.PCF.SmoothLabels
import InfinitaryCombinatorics.PCF.Bounds

/-!
# Local incidence budgets for a generating family

A coordinate may belong to fewer rows than its own regular factor.
Neither the raw family nor the entire spectrum needs a common bound on
the number of rows in terms of the least raw factor.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {G : X → Set I} {η : Cardinal.{u}}

/-- Each column of the incidence matrix fits strictly below its factor. -/
def LightIncidence (a : I → Cardinal.{u}) (G : X → Set I) : Prop :=
  ∀ i, #{x // i ∈ G x} < a i

/-- Only entries inside their own row are bounded. -/
theorem LightIncidence.bound (sp : LightIncidence a G) (hr : ∀ i, (a i).IsRegular)
    (v : X → Section a) : ∃ g : Section a, ∀ x i, i ∈ G x → v x i < g i := by
  choose g hg using fun i => strict_bound (hr i) (sp i)
    (fun x : {x // i ∈ G x} => v x.val i)
  exact ⟨g,fun x i h => hg i ⟨x,h⟩⟩

/-- At each regular threshold above the domain size, all the lower rows
together are strictly fewer than the threshold. -/
theorem LightIncidence.short (sp : LightIncidence a G)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (hg : ∀ x, Generates a (b x) (G x))
    (he : η.IsRegular) (hi : #I < η) : #{x // b x < η} < η := by
  let A (i) := {x | i ∈ G x ∧ b x < η}
  have sub : {x | b x < η} ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨_,U,hu,ht⟩ := hb x
    obtain ⟨i,h⟩ := Set.nonempty_iff_ne_empty.mpr (show G x ≠ ∅ from
      fun e => ultra_generator hr hp (hg x) hu ht (e.symm ▸ U.empty_small))
    exact mem_iUnion.mpr ⟨i,h,hx⟩
  refine (mk_le_mk_of_subset sub).trans_lt (mk_iUnion_le_sum_mk.trans_lt
    (sum_lt_of_isRegular he hi fun i => ?_))
  rcases (A i).eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,mk_eq_zero_iff.mpr (by infer_instance)]
    exact he.pos
  exact ((mk_le_mk_of_subset (show A i ⊆ {y | i ∈ G y} from fun _ h => h.1)).trans_lt
    (sp i)).trans (((hg x).le hr hx.1).trans_lt hx.2)

/-- A common bound for every code of every lower row at once,
simultaneously at all the true cofinalities represented by the rows. -/
theorem LightIncidence.diagonal (sp : LightIncidence a G)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (hg : ∀ x, Generates a (b x) (G x))
    (v : ∀ x, Point (b x) → Section a) :
    ∃ g : Section a, ∀ x y, b x < b y → ∀ z (U : Ideal I), U.IsUltrafilterDual →
      HasTrueCofinality (frame a U) (length (b y)) →
      U.Eventually fun i => v x z i < g i := by
  classical
  let T (y : X) := Σ x : {x // b x < b y}, Point (b x.val)
  have small (y : X) : #(T y) < b y := by
    obtain ⟨i,h⟩ := (hb y).lower hr
    exact (mk_sigma _).trans_lt (sum_lt_of_isRegular (hb y).1
      (sp.short hr hp hb hg (hb y).1 ((hp i).trans_le h))
      (fun x => (mk_ord_toType _).trans_lt x.property))
  choose H hH using fun y => progressive_directed hr hp (b y) (T y)
    (small y) (fun t => v t.1.val t.2)
  change X → Section a at H
  obtain ⟨g,hg'⟩ := sp.bound hr H
  refine ⟨g,fun x y h z U hu ht => ?_⟩
  have ev := positive_threshold a hu ht le_rfl _ (hH y ⟨⟨x,h⟩,z⟩)
  have inside := (hu.small_or_compl_small _).resolve_left
    (ultra_generator hr hp (hg y) hu ht)
  exact U.eventually_mono (U.eventually_and ev inside) fun i hi =>
    (show v x z i ≤ H y i from hi.1.1).trans_lt (hg' y i hi.2)

end InfinitaryCombinatorics.PCF
