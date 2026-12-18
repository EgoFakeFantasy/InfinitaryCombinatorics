import StemValues

/-! Inserting arbitrary old slaloms without increasing the stem.
The singleton specialization respects the identity width at zero. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem
open Localization
variable {ω A T b i s F H n p q t m : M.Domain} {U : M.Domain → Prop} {C R : BinarySchema 1}

/-- The singleton code has an empty zeroth slot. It agrees with the
literal singleton code on the rest of the internal naturals. -/
theoremₛ thin {f} (ff : M.IsSetFunctionFromTo pairs f ω ω) :
    ∃ s, Slalom_d pairs ω s ω ∧ ∀ i a x, Entry_d M i a s → Entry_d M i x f →
      (∃ t, M.mem t i) → M.mem x a := by
  obtainₛ P, py := ⟪𝒫(ω)⟫
  obtainₛ g,fn,read :=
    ⟪i ∈ ω ↦ a ∈ P | ∀ x, x ∈ a ↔ (∃ t ∈ i, entry_sat_l(i,x,f))⟫ using pairs
  case total =>
    intro i _
    obtainₛ a,law := ⟪x ∈ ω | ∃ t ∈ i, entry_sat_l(i,x,f)⟫
    refine ⟨a,fun x => ⟨fun hx => ((law x).mp hx).2,?_⟩⟩
    rintro ⟨t,ht,ix⟩
    exact (law x).mpr ⟨ff.output_mem_of_pairMember ix,t,ht,ix⟩
  case unique =>
    intro _ _ a b ha hb
    exact Z.1.eq_of_same_members a b (fun x => (ha x).trans (hb x).symm)
  case bound =>
    intro i a _ ha
    apply (py a).mpr
    intro x hx
    obtain_dep ⟨_,_,ix⟩ := (ha x).mp hx
    exact ff.output_mem_of_pairMember ix
  have slots i a (ia : Entry_d M i a g) := ((read i a).mp ia).2
  refine ⟨g,⟨P,py,fn,?_⟩,?_⟩
  · intro i a ia
    by_cases e : ∃ t, M.mem t i
    · obtain_dep ⟨t,ht⟩ := e
      obtain_dep ⟨j,hj,_⟩ := ZF.exists_constantFunction zf pairs (source := a) ht
      refine ⟨j,hj,fun x y u xu yu => ?_⟩
      obtain_dep ⟨_,_,ix⟩ := (slots i a ia x).mp (hj.input_mem_of_pairMember xu)
      obtain_dep ⟨_,_,iy⟩ := (slots i a ia y).mp (hj.input_mem_of_pairMember yu)
      exact ff.1.2 i x y ix iy
    apply ZF.exists_inclusionInjection zf pairs
    intro x hx
    obtain_dep ⟨t,ht,_⟩ := (slots i a ia x).mp hx
    exact (e ⟨t,ht⟩).elim
  rintro i a x ia ix ⟨t,ht⟩
  exact (slots i a ia x).mpr ⟨t,ht,ix⟩

variable (M : Structure.{u}) in
set_predicate Includes_d / includes_m (f p) in M :=
  ⟪∃ s F, kpair_sat_l(p,s,F) ∧ f ∈ F⟫

theoremₛ insert_slalom (hw : M.IsOmega ω) (pos : Order_d antiStemTest avoidTest pairs ω A T b)
    (gen : Generic_d M A T A U) {f} (sl : Slalom_d pairs ω f ω) :
    ∃ p, U p ∧ Includes_d M f p := by
  let ρ := (Definable.nilEnv ω).push f
  let φ : UnarySchema 1 := { code := closedₛ includes_m (.bound 1) .newest }
  have read p : φ.denote ρ p ↔ Includes_d M f p :=
    readₛ includes_sat_l M Z.1 (ρ.push p) (.bound 1) .newest
  suffices ∃ p, U p ∧ φ.denote ρ p by
    obtain_dep ⟨p,hp,h⟩ := this
    exact ⟨p,hp,(read p).mp h⟩
  apply Mathias.meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨_,⟨Y,W,P,Q,py,prod,pp,pq,sp⟩,mem,_,edge,_⟩ := pos
  obtain_dep ⟨pool,s,F,ps,ok⟩ := (mem p).mp hp
  obtain_dep ⟨t,ht,G,hG,pt⟩ := (sp p).mp pool
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps pt
  have fp : M.mem f P := by
    have fn := slalom_fn Z py sl
    apply (pp f).mpr
    intro v hv
    obtain_dep ⟨i,a,va⟩ := fn.1.1 v hv
    have ia : Entry_d M i a f := ⟨v,va,hv⟩
    exact (prod v).mpr ⟨i,fn.input_mem_of_pairMember ia,a,fn.output_mem_of_pairMember ia,va⟩
  obtain_dep ⟨H,ins⟩ := KP.exists_insert kp F f
  obtain_dep ⟨q,qs⟩ := (pairs).total s H
  have hq : M.mem q A := by
    obtain ⟨seq,fin,all⟩ := (anti_read Z ω s F).mp ok
    refine (mem q).mpr ⟨(sp q).mpr ⟨s,ht,H,(pq H).mpr ?_,qs⟩,s,H,qs,
      (anti_read Z ω s H).mpr ⟨seq,ZF.finite_insert_l pairs zf hw fin ins,?_⟩⟩
    · exact fun g hg => ((ins g).mp hg).elim ((pq F).mp hG g) (fun eq => eq.symm ▸ fp)
    exact fun g hg => ((ins g).mp hg).elim (all g) (fun eq => eq.symm ▸ sl)
  exact ⟨q,hq,(edge q p).mpr ⟨hq,hp,s,H,s,F,qs,ps,fun _ x => x,
    fun x hx => (ins x).mpr (.inl hx),fun _ h => .inl h⟩,
    (read q).mpr ⟨s,H,qs,(ins f).mpr (.inr rfl)⟩⟩

end Stem

end InfinitaryCombinatorics.CountableSupport
