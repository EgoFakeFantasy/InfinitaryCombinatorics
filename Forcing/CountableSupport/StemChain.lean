import SlotOrders
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! A countable internal labelling for natural stems. If taking
unions preserves admissibility at fixed stem, an antichain injects into
the model's own space of finite sequences. This criterion does not
apply to the reserve condition for localization. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Stem

def Admits (C : BinarySchema 1) (ω s F : M.Domain) :=
  C.denote (⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env M 1) s F

def FreeSide (C : BinarySchema 1) : Prop :=
  ∀ (N : Structure.{u}) (nz : N.Models ZFC) (ω : N.Domain), N.IsOmega ω →
    let I := kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l nz)))
    ∀ s F, Admits (M := N) C ω s F →
      (∃ n, N.mem n ω ∧ N.IsSetFunctionFromTo I s n ω) ∧
      ∀ G H, Admits (M := N) C ω s G → N.IsUnionOfTwo H F G → Admits (M := N) C ω s H

theoremₛ natStem_free : FreeSide.{u} natStemTest := by
  intro N nz ω hw I s F
  have read (D) : Admits (M := N) natStemTest ω s D ↔ NatStem_d I ω s D := by
    unfold Admits natStemTest
    exact readₛ natStem_sat_l I nz.1
      (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env N 1).push s).push D)
      (.bound 2) (.bound 1) .newest
  intro h
  obtain ⟨seq, small, good⟩ := (read _).mp h
  refine ⟨seq, fun G H g u => ?_⟩
  obtain ⟨_, sm, ok⟩ := (read _).mp g
  exact (read H).mpr ⟨seq, ZF.finite_union_l I (ZFC.models_zf_l nz) hw small sm u,
    fun i hi => ((u i).mp hi).elim (good i) (ok i)⟩

theoremₛ antiStem_free : FreeSide.{u} antiStemTest := by
  intro N nz ω hw I s F
  have read (D) : Admits (M := N) antiStemTest ω s D ↔ AntiStem_d I ω s D := by
    unfold Admits antiStemTest
    exact readₛ antiStem_sat_l I nz.1
      (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env N 1).push s).push D)
      (.bound 2) (.bound 1) .newest
  intro h
  obtain ⟨seq, small, good⟩ := (read _).mp h
  refine ⟨seq, fun G H g u => ?_⟩
  obtain ⟨_, sm, ok⟩ := (read _).mp g
  exact (read H).mpr ⟨seq, ZF.finite_union_l I (ZFC.models_zf_l nz) hw small sm u,
    fun i hi => ((u i).mp hi).elim (good i) (ok i)⟩

variable {C R : BinarySchema 1} {ω A T b : M.Domain}

/-- Combining side conditions keeps the stem, even when the lower bound
will itself have to be combined with more conditions in the same piece. -/
theoremₛ merge_stem (free : FreeSide.{u} C) (hw : M.IsOmega ω)
    (pos : Order_d C R pairs ω A T b) {p q s F G}
    (hp : M.mem p A) (hq : M.mem q A) (ps : KPair_d M p s F) (qs : KPair_d M q s G) :
    ∃ r H, M.mem r A ∧ KPair_d M r s H ∧ Entry_d M r p T ∧ Entry_d M r q T := by
  obtain_dep ⟨_, ⟨_, _, _, _, _, _, _, power, product⟩, mem, _, edge, _⟩ := pos
  obtain_dep ⟨pu, t, X, pt, vf⟩ := (mem _).mp hp
  obtain_dep ⟨qu, u, Y, qu', vg⟩ := (mem _).mp hq
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M ps pt
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M qs qu'
  obtain_dep ⟨_, hs, _, hF, p'⟩ := (product _).mp pu
  obtain_dep ⟨_, _, _, hG, q'⟩ := (product _).mp qu
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M ps p'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M qs q'
  obtainₛ H, un := ⟪F ∪ G⟫
  obtain_dep ⟨r, rs⟩ := (pairs).total s H
  have hr : M.mem r A := by
    refine (mem r).mpr ⟨(product r).mpr ⟨s, hs, H, (power H).mpr ?_, rs⟩,
      s, H, rs, (free M Z ω hw s F vf).2 G H vg un⟩
    intro f hf
    exact ((un f).mp hf).elim ((power F).mp hF f) ((power G).mp hG f)
  refine ⟨r, H, hr, rs,
    (edge r p).mpr ⟨hr, hp, s, H, s, F, rs, ps, fun _ h => h,
      fun x hx => (un x).mpr (Or.inl hx), fun _ h => Or.inl h⟩,
    (edge r q).mpr ⟨hr, hq, s, H, s, G, rs, qs, fun _ h => h,
      fun x hx => (un x).mpr (Or.inr hx), fun _ h => Or.inl h⟩⟩

theoremₛ compatible (free : FreeSide.{u} C) (hw : M.IsOmega ω)
    (pos : Order_d C R pairs ω A T b) {p q s F G}
    (hp : M.mem p A) (hq : M.mem q A) (ps : KPair_d M p s F) (qs : KPair_d M q s G) :
    Cmp_d M A T A p q := by
  obtain_dep ⟨r, _, hr, _, rp, rq⟩ := merge_stem Z free hw pos hp hq ps qs
  exact ⟨r, ⟨hr, fun eq => KP.mem_irrefl_d kp A (eq ▸ hr), rp⟩, rq⟩

/-- A countable set of labels and pairwise compatibility inside
each fibre suffice. The label map itself is an internal function. -/
theoremₛ labelled_ccc (pos : Order_d C R pairs ω A T b)
    {S} (count : M.CardinalLessOrEqual pairs S ω)
    (bound : ∀ s F, Admits (M := M) C ω s F → M.mem s S)
    (merge : ∀ {p q s F G}, M.mem p A → M.mem q A →
       KPair_d M p s F → KPair_d M q s G →
       Admits (M := M) C ω s F → Admits (M := M) C ω s G → Cmp_d M A T A p q) :
    Ccc_d M pairs ω A T A := by
  intro D ant
  obtain_dep ⟨i,inj⟩ := count
  obtain_dep ⟨_,_,mem,_⟩ := pos
  have admissible {p s F} (hp : M.mem p D) (ps : KPair_d M p s F) :
      Admits (M := M) C ω s F := by
    obtain_dep ⟨_,t,G,pt,vg⟩ := (mem p).mp (ant.1 p hp).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps pt
    exact vg
  have project (p) (hp : M.mem p D) : ∃ s, ∃ F, KPair_d M p s F := by
    obtain_dep ⟨_, s, F, ps, _⟩ := (mem p).mp (ant.1 p hp).1
    exact ⟨s,F,ps⟩
  obtainₛ f, fn, read := ⟪p ∈ D ↦ s ∈ S | ∃ F, kpair_sat_l(p,s,F)⟫ using pairs
  case unique =>
    rintro p _ s t ⟨_, ps⟩ ⟨_, pt⟩
    exact (kpair_injective_l M ps pt).1
  case bound =>
    rintro p s hp ⟨F, ps⟩
    exact bound s F (admissible hp ps)
  refine ZF.exists_compositionInjection zf pairs (first := f) ⟨fn, ?_⟩ inj
  intro p q s a b
  obtain_dep ⟨hp, F, ps⟩ := (read p s).mp a
  obtain_dep ⟨hq, G, qs⟩ := (read q s).mp b
  exact ant.2 p q hp hq
    (merge (ant.1 p hp).1 (ant.1 q hq).1 ps qs (admissible hp ps) (admissible hq qs))

theoremₛ ccc (free : FreeSide.{u} C) (hw : M.IsOmega ω)
    (pos : Order_d C R pairs ω A T b) : Ccc_d M pairs ω A T A := by
  obtain_dep ⟨S, space, count⟩ := ZF.fseq_countable_space_l pairs zf hw (X := ω)
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
  exact labelled_ccc Z pos count (fun s F h => (space s).mpr (free M Z ω hw s F h).1)
    (fun hp hq ps qs _ _ => compatible Z free hw pos hp hq ps qs)

end Stem
end InfinitaryCombinatorics.CountableSupport
