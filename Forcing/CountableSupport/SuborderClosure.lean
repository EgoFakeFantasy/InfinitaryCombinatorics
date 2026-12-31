import VerticalSmall

/-! The small-set closure needed for intersections with a chain-condition forcing. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
section
variable (M : Structure.{u})

set_predicate Restrict_d / restrict_m (D V B R) in M :=
  ⟪B ⊆ D ∧ ∀ p q, entry_sat_l(p,q,R) ↔ p ∈ B ∧ q ∈ B ∧ entry_sat_l(p,q,V)⟫

set_predicate Misses_d / misses_m (D V A p) in M :=
  ⟪∀ a ∈ A, ¬ cmp_sat_l(D,V,D,p,a)⟫

set_predicate MeetsPair_d / meetsPair_m (D V B) in M :=
  ⟪∀ p ∈ B, ∀ q ∈ B, cmp_sat_l(D,V,D,p,q) →
    ∃ r ∈ B, entry_sat_l(r,p,V) ∧ entry_sat_l(r,q,V)⟫
end

variable (I : kpair_convention_l.Interpretation M) in
/-- Reflect only the witnesses needed for compatibility and
for non-predensity of small sets of conditions. -/
set_predicate Closed_d / closed_m (κ D V B) in M using I :=
  ⟪MeetsPair_d(D,V,B) ∧ ∀ A, A ⊆ B → Short_d(κ,A) →
    (∃ x ∈ D, Misses_d(D,V,A,x)) → ∃ p ∈ B, Misses_d(D,V,A,p)⟫

include Z in
theoremₛ restrict (sub : M.MemberSubset B D) (V : M.Domain) :
    ∃ R, Restrict_d M D V B R := by
  obtainₛ R,_rel,law := ⟪p, q ∈ B | entry_sat_l(p,q,V)⟫ using pairs
  exact ⟨R,sub,law⟩

include Z in
theoremₛ order_of (L : order D V D) (r : Restrict_d M D V B R) : order B R B := by
  obtain ⟨sub,law⟩ := r
  refine ⟨fun p hp => (law p p).mpr ⟨hp,hp,L.refl p (sub p hp)⟩,
    fun p q s hp hq hs pq qs => (law p s).mpr ⟨hp,hs,?_⟩,?_⟩
  · exact L.trans p q s (sub p hp) (sub q hq) (sub s hs)
      ((law p q).mp pq).2.2 ((law q s).mp qs).2.2
  exact fun p _ e => (KP.mem_irrefl_d kp B ((law p B).mp e).2.1).elim

include Z in
theoremₛ compare (r : Restrict_d M D V B R) (meet : MeetsPair_d M D V B)
    (hp : M.mem p B) (hq : M.mem q B) :
    cmp D V D p q ↔ cmp B R B p q := by
  constructor
  · intro h
    obtain_dep ⟨s,hs,sp,sq⟩ := meet p hp q hq h
    exact ⟨s,⟨hs,nz Z hs,(r.2 s p).mpr ⟨hs,hp,sp⟩⟩,(r.2 s q).mpr ⟨hs,hq,sq⟩⟩
  rintro ⟨s,sp,sq⟩
  have hs := r.1 s sp.1
  exact ⟨s,⟨hs,nz Z hs,((r.2 s p).mp sp.2.2).2.2⟩,((r.2 s q).mp sq).2.2⟩

include Z in
theoremₛ antichain (r : Restrict_d M D V B R) (meet : MeetsPair_d M D V B)
    (a : Antichain_d M B R B A) : Antichain_d M D V D A := by
  refine ⟨fun p hp => ⟨r.1 p (a.1 p hp).1,nz Z (r.1 p (a.1 p hp).1)⟩,?_⟩
  exact fun p q hp hq h => a.2 p q hp hq ((compare Z r meet (a.1 p hp).1 (a.1 q hq).1).mp h)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
