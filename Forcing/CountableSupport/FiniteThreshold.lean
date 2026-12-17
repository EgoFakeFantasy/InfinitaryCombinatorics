import DifferenceFamily

/-! A uniform separation threshold for finitely many distinct codes. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open YesMetaZFC.SetTheory.Combinatorics
variable {w h k A J E L i j f g s B X Y v R P N m t F H c a b D : M.Domain}

/-- Choose internal witnesses for an internally finite family, then
bound the range in ω. This also handles the empty family. -/
theoremₛ finite_threshold (hw : M.IsOmega w) (fin : Finite_d pairs w A) {n}
    (φ : BinarySchema n) (ρ : Env M n)
    (choose : ∀ p, M.mem p A → ∃ t, M.mem t w ∧ φ.denote ρ p t) :
    ∃ a, M.mem a w ∧ ∀ p, M.mem p A → ∃ t, M.mem t a ∧ φ.denote ρ p t := by
  obtain_dep ⟨U,fu,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ choose
  obtainₛ D, ran := ⟪ranₛ(U)⟫
  obtain_dep ⟨m,hm,size⟩ := fin
  have tiny : Finite_d pairs w D :=
    ⟨m,hm,small_range Z ((hw.isOrdinal kp).mem hm) size fu.1 fu.2.1 ran⟩
  obtain_dep ⟨a,ha,bound⟩ := ZF.finite_nat_bound_l pairs zf hw tiny
    (fun t ht => ((ran t).mp ht).elim fun _ e => fu.output_mem_of_pairMember e)
  refine ⟨a,ha,fun p hp => ?_⟩
  obtain_dep ⟨t,_,pt⟩ := fu.2.2 p hp
  exact ⟨t,bound t ((ran t).mpr ⟨p,pt⟩),law p t pt⟩

variable (M : Structure.{u}) in
private set_predicate Ready_d / ready_m (w s p t) in M :=
  ⟪∀ f g, kpair_sat_l(p,f,g) → ∀ i ∈ w, t ∈ i → ∀ x ∈ w,
    entry_sat_l(i,x,f) → entry_sat_l(i,x,s) ∧
      (entry_sat_l(i,x,g) → Formula.satisfies_extensionalEq_iff_eq(f,g))⟫

private theoremₛ ready (hw : M.IsOmega w) (ed : EDFamily pairs w F)
    (hit : ∀ f, M.mem f F → Captures M w f s) {p} (hf : M.mem f F)
    (hg : M.mem g F) (fg : KPair_d M p f g) :
    ∃ t, M.mem t w ∧ Ready_d M w s p t := by
  obtain_dep ⟨n,hn,caught⟩ := hit f hf
  have avoid : ∃ m, M.mem m w ∧ ∀ i, M.mem i w → M.mem m i →
      ∀ x, M.mem x w → Entry_d M i x f → Entry_d M i x g → f = g := by
    apply Classical.byContradiction
    intro never
    have eq : f = g := by
      apply ed.2 f g hf hg
      intro m hm
      apply Classical.byContradiction
      intro miss
      exact never ⟨m,hm,fun i hi mi x hx ix iy => (miss ⟨i,hi,mi,x,hx,ix,iy⟩).elim⟩
    exact never ⟨n,hn,fun _ _ _ _ _ _ _ => eq⟩
  obtain_dep ⟨m,hm,law⟩ := avoid
  obtain_dep ⟨t,ht,nt,mt⟩ := above_two Z hw hn hm
  refine ⟨t,ht,?_⟩
  intro u v uv i hi ti x hx ix
  obtain ⟨e,r⟩ := pairs.injective fg uv
  subst u
  subst v
  have tr := ((hw.isOrdinal kp).mem hi).transitive
  exact ⟨caught i hi (fun bad => KP.mem_irrefl_d kp i (tr n (tr t ti n nt) i bad)) x hx ix,
    law i hi (tr t ti m mt) x hx ix⟩

/-- Eventually the restrictions of evaluation to a finite family of
pairwise eventually different reals are injections into the slot. -/
theoremₛ distinct_on_tail (hw : M.IsOmega w) (ed : EDFamily pairs w F)
    (hit : ∀ f, M.mem f F → Captures M w f s) (fin : Finite_d pairs w F) :
    ∃ a, M.mem a w ∧ ∀ i, M.mem i w → M.mem a i → ∀ f g, M.mem f F → M.mem g F →
      ∀ x, M.mem x w → Entry_d M i x f → Entry_d M i x s ∧ (Entry_d M i x g → f = g) := by
  obtainₛ W, prod := ⟪F × F⟫ using pairs
  have small := ZF.finite_product_l pairs zf hw fin fin prod
  let ρ := ((Definable.nilEnv w).push w).push s
  let φ : BinarySchema 2 := {
    code := closedₛ ready_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel p t : φ.denote ρ p t ↔ Ready_d M w s p t :=
    readₛ ready_sat_l M Z.1 ((ρ.push p).push t)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨a,ha,bound⟩ := finite_threshold Z hw small φ ρ (by
    intro p hp
    obtain_dep ⟨f,hf,g,hg,fg⟩ := (prod p).mp hp
    obtain_dep ⟨t,ht,law⟩ := ready Z hw ed hit hf hg fg
    exact ⟨t,ht,(rel p t).mpr law⟩)
  refine ⟨a,ha,?_⟩
  intro i hi ai f g hf hg
  obtain_dep ⟨p,fg⟩ := pairs.total f g
  obtain_dep ⟨t,ta,r⟩ := bound p ((prod p).mpr ⟨f,hf,g,hg,fg⟩)
  exact (rel p t).mp r f g fg i hi (((hw.isOrdinal kp).mem hi).transitive a ai t ta)

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
