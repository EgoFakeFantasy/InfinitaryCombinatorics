import RectangleDense

/-! A dense test for a name in the first extension and a condition on the second side. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
section
variable (M : Structure.{u})
set_predicate Accept_d / accept_m (b B R f r s) in M :=
  ⟪∃ c, check_sat_l(b,s,c) ∧ mem_force_sat_l(B,R,B,r,c,f)⟫

set_predicate Try_d / tryPair_m (b B R C J f r s) in M :=
  ⟪∃ a ∈ B, ∃ z ∈ C, entry_sat_l(a,r,R) ∧ entry_sat_l(z,s,J) ∧ Accept_d(b,B,R,f,a,z)⟫

set_predicate Answer_d / answer_m (b B R C J f p r s) in M :=
  ⟪¬ cmp_sat_l(C,J,C,s,p) ∨ (entry_sat_l(s,p,J) ∧
    (Accept_d(b,B,R,f,r,s) ∨ ¬ Try_d(b,B,R,C,J,f,r,s)))⟫
end

include Z in
/-- The name f need only be dense below p in the actual
extension. Keep both kinds of failure visible in the ground test. -/
theoremₛ test_pairs (O : order B R B) (L : order C J C)
    (b f : M.Domain) (hp : M.mem p C) : ∃ A, DensePairs_d M B R C J A ∧
      ∀ r s, ent r s A → Answer_d M b B R C J f p r s := by
  obtainₛ P,prod := ⟪B × C⟫ using pairs
  obtainₛ A,law := ⟪x ∈ P | ∃ r s, kpair_sat_l(x,r,s) ∧ Answer_d(b,B,R,C,J,f,p,r,s)⟫
  have put r (hr : M.mem r B) s (hs : M.mem s C) (h : Answer_d M b B R C J f p r s) :
      ent r s A := by
    obtain_dep ⟨v,key⟩ := pairs.total r s
    exact ⟨v,key,(law v).mpr ⟨(prod v).mpr ⟨r,hr,s,hs,key⟩,r,s,key,h⟩⟩
  refine ⟨A,?_,?_⟩
  · intro r hr s hs
    by_cases ok : cmp C J C s p
    · obtain_dep ⟨t,ts,tp⟩ := ok
      by_cases hit : Try_d M b B R C J f r t
      · obtain_dep ⟨a,ha,z,hz,ar,zt,yes⟩ := hit
        exact ⟨a,ha,z,hz,ar,L.trans _ _ _ hz ts.1 hs zt ts.2.2,put a ha z hz
          (.inr ⟨L.trans _ _ _ hz ts.1 hp zt tp,.inl yes⟩)⟩
      exact ⟨r,hr,t,ts.1,O.refl _ hr,ts.2.2,put r hr t ts.1 (.inr ⟨tp,.inr hit⟩)⟩
    exact ⟨r,hr,s,hs,O.refl _ hr,L.refl _ hs,put r hr s hs (.inl ok)⟩
  rintro r s ⟨v,key,hv⟩
  obtain_dep ⟨_,a,z,tag,h⟩ := (law v).mp hv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
  exact h

end Matrix
end InfinitaryCombinatorics.CountableSupport
