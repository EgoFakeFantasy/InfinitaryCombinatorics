import FamilyReading

/-! Local tables and positive traces of a terminal relation on reals. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RowTrace

variable {ω w κ γ b δ α β F K D V L B R C G P A i j x y Y X H T q a p c k r E S n W J U I : M.Domain}

section
variable (M : Structure.{u})

/-- A table uses only conditions available in the indicated row. -/
set_predicate LocalTable_d / localTable_m (w B H) in M :=
  ⟪∀ z ∈ H, ∃ n ∈ w, ∃ p ∈ B, kpair_sat_l(z,n,p)⟫

set_predicate Decode_d / decode_m (w G H X) in M :=
  ⟪X ⊆ w ∧ ∀ n ∈ w, n ∈ X ↔ ∃ p ∈ G, entry_sat_l(n,p,H)⟫

/-- Positive information about an arbitrary relation on reals. The
ground table T records the decision for the pair (index, real code). -/
set_predicate Tag_d / tag_m (T i H p) in M :=
  ⟪∃ z, kpair_sat_l(z,i,H) ∧ entry_sat_l(z,p,T)⟫

set_predicate Seen_d / seen_m (w C G T B i X) in M :=
  ⟪∃ H ∈ C, localTable_sat_l(w,B,H) ∧ decode_sat_l(w,G,H,X) ∧
    ∃ p ∈ G, p ∈ B ∧ tag_sat_l(T,i,H,p)⟫

end

theorem local_edge (loc : LocalTable_d M w B H) (edge : Entry_d M i p H) : M.mem p B := by
  obtain_dep ⟨z,pair,hz⟩ := edge
  obtain_dep ⟨n,_,q,hq,eq⟩ := loc z hz
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair eq
  exact hq

theorem local_mono (loc : LocalTable_d M w B H) (sub : M.MemberSubset B D) :
    LocalTable_d M w D H := by
  intro z hz
  obtain_dep ⟨n,hn,p,hp,pair⟩ := loc z hz
  exact ⟨n,hn,p,sub p hp,pair⟩

theorem seen_mono (seen : Seen_d M w C G T B i X) (sub : M.MemberSubset B D) :
    Seen_d M w C G T D i X := by
  obtain_dep ⟨H,hH,loc,read,p,hp,pb,tag⟩ := seen
  exact ⟨H,hH,local_mono loc sub,read,p,hp,sub p pb,tag⟩

include Z in
theorem decode_unique (fst : Decode_d M w G H X) (snd : Decode_d M w G H Y) : X = Y := by
  apply Z.1.eq_of_same_members
  intro n
  exact ⟨fun h => (snd.2 n (fst.1 n h)).mpr ((fst.2 n (fst.1 n h)).mp h),
    fun h => (fst.2 n (snd.1 n h)).mpr ((snd.2 n (snd.1 n h)).mp h)⟩

/-- In the final model code all the positive instances by a subset of
the old product of indices and tables. Many tables can read the same real. -/
theorem report {L} (prod : M.IsCartesianProduct pairs L κ C) (w G A : M.Domain) :
    ∃ Y, M.MemberSubset Y L ∧ ∀ i H z, M.mem i κ → M.mem H C → KPair_d M z i H →
      ∀ X, Decode_d M w G H X → (M.mem z Y ↔ Entry_d M i X A) := by
  obtainₛ Y,test := ⟪z ∈ L | ∃ i H X, kpair_sat_l(z,i,H) ∧
    decode_sat_l(w,G,H,X) ∧ entry_sat_l(i,X,A)⟫
  refine ⟨Y,fun z hz => ((test z).mp hz).1,?_⟩
  intro i H z hi hH pair X read
  constructor
  · intro hz
    obtain_dep ⟨_,a,K,Y,ay,read',hit⟩ := (test z).mp hz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair ay
    exact decode_unique Z read' read ▸ hit
  intro hit
  exact (test z).mpr ⟨(prod z).mpr ⟨i,hi,H,hH,pair⟩,i,H,X,pair,read,hit⟩

end RowTrace
end InfinitaryCombinatorics.CountableSupport
