import CantorClopen

/-! Counting copies by resetting a finite set of bits. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf

variable (M : Structure.{u}) in
set_predicate Patch_d / patch_m (D t x z) in M :=
  ⟪∀ i, i ∈ z ↔ i ∈ t ∨ (i ∈ x ∧ i ∉ D)⟫

include Z in
theoremₛ patch (D t x : M.Domain) : ∃ z, Patch_d M D t x z := by
  obtainₛ y,away := ⟪i ∈ x | i ∉ D⟫
  obtainₛ z,un := ⟪t ∪ y⟫
  exact ⟨z,fun i => (un i).trans (or_congr Iff.rfl (away i))⟩

theorem patch_on (p : Patch_d M D t x z) : Agree_d M D t z := by
  intro i hi
  exact ⟨fun h => (p i).mpr (.inl h),fun h =>
    ((p i).mp h).elim id fun e => (e.2 hi).elim⟩

theorem patch_off (p : Patch_d M D t x z) (sub : M.MemberSubset t D) (hi : ¬ M.mem i D) :
    M.mem i x ↔ M.mem i z := by
  exact ⟨fun h => (p i).mpr (.inr ⟨h,hi⟩),fun h =>
    ((p i).mp h).elim (fun h => (hi (sub i h)).elim) And.left⟩

theorem patch_sub (p : Patch_d M D t x z) (st : M.MemberSubset t n) (sx : M.MemberSubset x n) :
    M.MemberSubset z n :=
  fun i h => ((p i).mp h).elim (st i) (fun h => sx i h.1)

include Z in
theoremₛ patch_unique (a : Patch_d M D t x u) (b : Patch_d M D t x v) : u = v :=
  Z.1.eq_of_same_members _ _ (fun i => (a i).trans (b i).symm)

include Z in
theoremₛ same_on (h : Agree_d M D x y) (sx : M.MemberSubset x D) (sy : M.MemberSubset y D) :
    x = y := Z.1.eq_of_same_members _ _ fun i =>
  ⟨fun g => (h i (sx i g)).mp g,fun g => (h i (sy i g)).mpr g⟩

include Z in
theoremₛ recover (a : Patch_d M D t x z) (b : Patch_d M D t y z)
    (sub : M.MemberSubset t D) (xy : Agree_d M D x y) : x = y := by
  apply Z.1.eq_of_same_members
  intro i
  by_cases h : M.mem i D
  · exact xy i h
  exact (patch_off a sub h).trans (patch_off b sub h).symm

/-- Freely resetting a fixed block gives as many disjoint copies as
there are allowed patterns. -/
theoremₛ reset_bits (ab : prod W A B) (small : ∀ t, M.mem t A → M.MemberSubset t D)
    (same : ∀ x y, M.mem x B → M.mem y B → Agree_d M D x y)
    (into : ∀ t x z, M.mem t A → M.mem x B → Patch_d M D t x z → M.mem z C) : card W C := by
  obtainₛ f,fn,read := ⟪v ∈ W ↦ z ∈ C | ∃ t x, kpair_sat_l(v,t,x) ∧ patch_sat_l(D,t,x,z)⟫ using pairs
  case total =>
    intro v hv
    obtain_dep ⟨t,_,x,_,tx⟩ := (ab v).mp hv
    obtain_dep ⟨z,hz⟩ := patch Z D t x
    exact ⟨z,t,x,tx,hz⟩
  case unique =>
    rintro v _ u z ⟨t,x,tx,p⟩ ⟨a,y,ay,q⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tx ay
    exact patch_unique Z p q
  case bound =>
    rintro v z hv ⟨t,x,tx,p⟩
    obtain_dep ⟨a,ha,y,hy,ay⟩ := (ab v).mp hv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tx ay
    exact into t x z ha hy p
  refine ⟨f,fn,?_⟩
  intro u v z uz vz
  obtain_dep ⟨hu,t,x,tx,p⟩ := (read u z).mp uz
  obtain_dep ⟨hv,s,y,sy,q⟩ := (read v z).mp vz
  obtain_dep ⟨a,ha,b,hb,a'⟩ := (ab u).mp hu
  obtain_dep ⟨c,hc,d,hd,c'⟩ := (ab v).mp hv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tx a'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M sy c'
  have eq := same_on Z (link (patch_on p) (flip (patch_on q))) (small t ha) (small s hc)
  subst s
  have eq' := recover Z p q (small t ha) (same x y hb hd)
  subst y
  exact kpair_unique_l M Z.1 tx sy

end CantorMass
end InfinitaryCombinatorics.CountableSupport
