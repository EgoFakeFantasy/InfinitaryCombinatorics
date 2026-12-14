import MathiasSparse
import FamilyReading

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

/-- Functions are actual graphs on the model's omega. -/
theorem graph_sub {f w P} (prod : M.IsCartesianProduct pairs P w w)
    (fn : M.IsSetFunctionFromTo pairs f w w) : M.MemberSubset f P := by
  intro p hp
  obtain_dep ⟨i, v, iv⟩ := fn.1.1 p hp
  have edge : Entry_d M i v f := ⟨p, iv, hp⟩
  exact (prod p).mpr ⟨i, fn.input_mem_of_pairMember edge, v, fn.output_mem_of_pairMember edge, iv⟩

/-- A prefix object which is a function in the final model is already
a function in that prefix. No absoluteness for arbitrary formulas is used. -/
theorem reflect_graph {N : Structure.{u}} (Z' : N.Models ZFC)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y) {f w}
    (fn : N.IsSetFunctionFromTo (kpair_interpretation_l N Z'.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))) (j f) (j w) (j w)) :
    M.IsSetFunctionFromTo pairs f w w := by
  obtain_dep ⟨P, prod⟩ := ZF.exists_cartesianProduct zf pairs w w
  have sub := graph_sub Z' (image_product_l j inj full prod) fn
  have edge := image_entry_iff_l j inj full (KP.exists_pair kp) Z'.1
  have mem {x y} : N.mem (j x) (j y) ↔ M.mem x y := image_member_l j inj full
  have total (i) (hi : M.mem i w) : ∃ v, M.mem v w ∧ Entry_d M i v f := by
    obtain_dep ⟨x, hx, ix⟩ := fn.2.2 _ (mem.mpr hi)
    obtain ⟨v, hv, rfl⟩ := (full w x).mp hx
    exact ⟨v, hv, (edge i v f).mpr ix⟩
  refine ⟨⟨?_, fun i x y ix iy => inj (fn.1.2 _ _ _ ((edge i x f).mp ix)
    ((edge i y f).mp iy))⟩, ?_, total⟩
  · intro p hp
    obtain_dep ⟨i, _, v, _, pair⟩ := (prod p).mp (mem.mp (sub _ (mem.mpr hp)))
    exact ⟨i, v, pair⟩
  · intro i
    exact ⟨fun hi => (total i hi).imp (fun _ h => h.2),
      fun ⟨v, iv⟩ => mem.mp (fn.input_mem_of_pairMember ((edge _ _ _).mp iv))⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate StageBound_d / stageBound_m (w W F C G a g) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(g, w, w) ∧
    (∀ f, Formula.satisfies_isFunctionFromTo_iff(f, w, w) →
      atStage_sat_l(W, F, C, G, f, a) → strict_sat_l(w, f, g))⟫

def CofinalBounds (I : kpair_convention_l.Interpretation M) (w ν : M.Domain) : Prop :=
  ∃ X, M.CardinalLessOrEqual I X ν ∧ (∀ g, M.mem g X → M.IsSetFunctionFromTo I g w w) ∧
    ∀ f, M.IsSetFunctionFromTo I f w w → ∃ g, M.mem g X ∧ Strict_d M w f g

def SmallBounded (I : kpair_convention_l.Interpretation M) (w ν : M.Domain) : Prop :=
  ∀ μ X, M.mem μ ν → M.CardinalLessOrEqual I X μ →
    (∀ f, M.mem f X → M.IsSetFunctionFromTo I f w w) →
      ∃ g, M.IsSetFunctionFromTo I g w w ∧ ∀ f, M.mem f X → Strict_d M w f g

theorem small_range {ν Y X G} (ord : M.IsOrdinal ν) (size : M.CardinalLessOrEqual pairs X ν)
    (fn : M.IsSetFunction pairs G) (dom : M.IsDomainOf pairs X G) (ran : M.IsRangeOf pairs Y G) :
    M.CardinalLessOrEqual pairs Y ν := by
  have onto : M.IsSetFunctionFromTo pairs G X Y := by
    refine ⟨fn, dom, ?_⟩
    intro x hx
    obtain_dep ⟨y, xy⟩ := (dom x).mp hx
    exact ⟨y, (ran y).mpr ⟨x, xy⟩, xy⟩
  exact ZF.ordinal_image_bound_l pairs zf ord size onto
    (fun y hy => ((ran y).mp hy).imp (fun x h => ⟨onto.input_mem_of_pairMember h, h⟩))

/-- The range of an internal cofinal sequence, with its size bound. -/
theorem cofinal_range {γ ν} (cf : M.IsCofinality pairs ν γ) :
    ∃ D, M.CardinalLessOrEqual pairs D ν ∧ M.MemberSubset D γ ∧ M.IsUnionOf γ D := by
  obtain_dep ⟨S, seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨D, ran, sup⟩ := seq.2.2.1.2.2
  obtain_dep ⟨id, bij⟩ := ZF.exists_identityBijection zf pairs ν
  have s := seq.2.1.1.1
  have small := small_range Z cf.1.1 ⟨id, bij.1⟩ s.2.1 s.2.2 ran
  have sub : M.MemberSubset D γ := by
    intro a ha
    obtain_dep ⟨i, ia⟩ := (ran a).mp ha
    exact seq.2.2.2 i ((s.2.2 i).mpr ⟨a, ia⟩) a ia
  exact ⟨D, small, sub, sup⟩

/-- Internal uniformization over the range of a cofinal sequence.
No enumeration of the final functions or continuum hypothesis is needed. -/
theorem cofinal_bounds {w W F C G ν γ}
    (prod : M.IsCartesianProduct pairs W w w) (cf : M.IsCofinality pairs ν γ)
    (bounds : ∀ a, M.mem a γ → ∃ g, StageBound_d pairs w W F C G a g)
    (read : ∀ f, M.IsSetFunctionFromTo pairs f w w → ∃ i, M.mem i γ ∧
      ∀ a, M.mem a γ → M.mem i a → AtStage_d M W F C G f a) :
    CofinalBounds (M := M) pairs w ν := by
  obtain_dep ⟨D, small, sub, sup⟩ := cofinal_range Z cf
  obtain_dep ⟨P, power⟩ := ZF.exists_powerSet zf W
  let ρ := (((((Definable.nilEnv w).push w).push W).push F).push C).push G
  let φ : BinarySchema 5 := {
    code := closedₛ stageBound_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel a g : φ.denote ρ a g ↔ StageBound_d pairs w W F C G a g :=
    readₛ stageBound_sat_l pairs Z.1 ((ρ.push a).push g) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨U, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := P) (by
    intro a ha
    obtain_dep ⟨g, hg⟩ := bounds a (sub a ha)
    exact ⟨g, (power g).mpr (graph_sub Z prod hg.1), (rel a g).mpr hg⟩)
  obtain_dep ⟨X, range⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  refine ⟨X, small_range Z cf.1.1 small fn.1 fn.2.1 range, ?_, ?_⟩
  · intro g hg
    obtain_dep ⟨a, ag⟩ := (range g).mp hg
    exact ((rel a g).mp (law a g ag)).1
  intro f hf
  obtain_dep ⟨i, hi, all⟩ := read f hf
  obtain_dep ⟨a, ha, ia⟩ := (sup i).mp hi
  obtain_dep ⟨g, _, ag⟩ := fn.2.2 a ha
  exact ⟨g, (range g).mpr ⟨a, ag⟩, ((rel a g).mp (law a g ag)).2 f hf (all a (sub a ha) ia)⟩

/-- Non-strict eventual domination on graphs of total functions. -/
def LeStar (N : Structure.{u}) (w f g : N.Domain) : Prop :=
  ∃ n, N.mem n w ∧ ∀ i, N.mem i w → N.mem n i → ∀ x y,
    Entry_d N i x f → Entry_d N i y g → x = y ∨ N.mem x y

def UnboundedFamily (I : kpair_convention_l.Interpretation M) (w X : M.Domain) : Prop :=
  (∀ f, M.mem f X → M.IsSetFunctionFromTo I f w w) ∧
    ∀ g, M.IsSetFunctionFromTo I g w w → ∃ f, M.mem f X ∧ ¬ LeStar M w f g

def DominatingFamily (I : kpair_convention_l.Interpretation M) (w X : M.Domain) : Prop :=
  (∀ g, M.mem g X → M.IsSetFunctionFromTo I g w w) ∧
    ∀ f, M.IsSetFunctionFromTo I f w w → ∃ g, M.mem g X ∧ LeStar M w f g

/-- The least cardinal bounding the size of a witness. Both the
witness and all competing families are quantified inside the model. -/
def LeastSize (I : kpair_convention_l.Interpretation M) (ν : M.Domain)
    (P : M.Domain → Prop) : Prop :=
  M.IsCardinal I ν ∧ (∃ X, M.CardinalLessOrEqual I X ν ∧ P X) ∧
    ∀ μ, M.mem μ ν → ∀ X, M.CardinalLessOrEqual I X μ → ¬ P X

theorem Strict_d.le {w f g} (h : Strict_d M w f g) : LeStar M w f g := by
  obtain_dep ⟨n, hn, h⟩ := h
  exact ⟨n, hn, fun i hi ni x y ix iy => Or.inr (h i hi ni x y ix iy)⟩

theorem Strict_d.not_ge {w f g} (hw : M.IsOmega w)
    (hf : M.IsSetFunctionFromTo pairs f w w) (hg : M.IsSetFunctionFromTo pairs g w w)
    (h : Strict_d M w f g) : ¬ LeStar M w g f := by
  obtain_dep ⟨n, hn, lt⟩ := h
  rintro ⟨m, hm, le⟩
  have ord := hw.isOrdinal kp
  have above : ∃ i, M.mem i w ∧ M.mem n i ∧ M.mem m i := by
    rcases ord.wellOrder.linear.compare n hn m hm with eq | nm | mn
    · obtain_dep ⟨i, mi, hi⟩ := hw.1.2 m hm
      exact ⟨i, hi, (mi n).mpr (Or.inr eq), mi.predecessor_mem⟩
    · obtain_dep ⟨i, mi, hi⟩ := hw.1.2 m hm
      exact ⟨i, hi, (mi n).mpr (Or.inl nm), mi.predecessor_mem⟩
    · obtain_dep ⟨i, ni, hi⟩ := hw.1.2 n hn
      exact ⟨i, hi, ni.predecessor_mem, (ni m).mpr (Or.inl mn)⟩
  obtain_dep ⟨i, hi, ni, mi⟩ := above
  obtain_dep ⟨x, hx, ix⟩ := hf.2.2 i hi
  obtain_dep ⟨y, _, iy⟩ := hg.2.2 i hi
  have xy := lt i hi ni x y ix iy
  rcases le i hi mi y x iy ix with eq | yx
  · exact KP.mem_irrefl_d kp x (eq ▸ xy)
  · exact KP.mem_irrefl_d kp x ((ord.mem hx).transitive y yx x xy)

theorem exact_bd {w ν} (hw : M.IsOmega w) (card : M.IsCardinal pairs ν)
    (lower : SmallBounded pairs w ν) (upper : CofinalBounds pairs w ν) :
    LeastSize pairs ν (UnboundedFamily pairs w) ∧ LeastSize pairs ν (DominatingFamily pairs w) := by
  obtain_dep ⟨X, size, family, dom⟩ := upper
  refine ⟨⟨card, ⟨X, size, family, ?_⟩, ?_⟩, ⟨card, ⟨X, size, family, ?_⟩, ?_⟩⟩
  · intro f hf
    obtain_dep ⟨g, hg, h⟩ := dom f hf
    exact ⟨g, hg, Strict_d.not_ge Z hw hf (family g hg) h⟩
  · intro μ lt Y small h
    obtain_dep ⟨g, hg, all⟩ := lower μ Y lt small h.1
    obtain_dep ⟨f, hf, no⟩ := h.2 g hg
    exact no (Strict_d.le (all f hf))
  · intro f hf
    obtain_dep ⟨g, hg, h⟩ := dom f hf
    exact ⟨g, hg, Strict_d.le h⟩
  · intro μ lt Y small h
    obtain_dep ⟨g, hg, all⟩ := lower μ Y lt small h.1
    obtain_dep ⟨f, hf, ge⟩ := h.2 g hg
    exact Strict_d.not_ge Z hw (h.1 f hf) hg (all f hf) ge

end InfinitaryCombinatorics.CountableSupport
