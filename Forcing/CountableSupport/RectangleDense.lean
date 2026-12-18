import RectangleLaw

/-! Dense sets of the product and the actual restrictions of an upper generic filter. -/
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

set_predicate DensePairs_d / densePairs_m (B R C J A) in M :=
  ⟪∀ p ∈ B, ∀ q ∈ C, ∃ r ∈ B, ∃ s ∈ C,
    entry_sat_l(r,p,R) ∧ entry_sat_l(s,q,J) ∧ entry_sat_l(r,s,A)⟫

set_predicate Projects_d / projects_m (B R C J D V) in M :=
  ⟪∀ A, DensePairs_d(B,R,C,J,A) → ∀ x ∈ D, ∃ y ∈ D, entry_sat_l(y,x,V) ∧
    ∃ r ∈ B, ∃ s ∈ C, entry_sat_l(y,r,V) ∧ entry_sat_l(y,s,V) ∧ entry_sat_l(r,s,A)⟫
end

theoremₛ projects (h : Apart_d M B R C J D V) : Projects_d M B R C J D V := by
  intro A dense x hx
  obtain_dep ⟨p,q,red⟩ := h x hx
  obtain_dep ⟨r,hr,s,hs,rp,sq,key⟩ := dense p red.2.1 q red.2.2.1
  obtain_dep ⟨y,hy,yx,yr,ys⟩ := red.2.2.2 r hr rp s hs sq
  exact ⟨y,hy,yx,r,hr,s,hs,yr,ys,key⟩

include Z in
theoremₛ meet_pairs (sub : M.MemberSubset B D) (other : M.MemberSubset C D)
    (pr : Projects_d M B R C J D V) (gen : Generic_d M D V D Ω)
    (dense : DensePairs_d M B R C J A) :
    ∃ r s, (M.mem r B ∧ Ω r) ∧ (M.mem s C ∧ Ω s) ∧ ent r s A := by
  obtainₛ Y,law := ⟪y ∈ D | ∃ r ∈ B, ∃ s ∈ C,
    entry_sat_l(y,r,V) ∧ entry_sat_l(y,s,V) ∧ entry_sat_l(r,s,A)⟫
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  obtain_dep ⟨y,gy,hy⟩ := gen.meets p gp Y (by
    intro x xp
    obtain_dep ⟨y,hy,yx,key⟩ := pr A dense x xp.1
    exact ⟨y,⟨hy,nz Z hy,yx⟩,(law y).mpr ⟨hy,key⟩⟩)
  obtain_dep ⟨_,r,hr,s,hs,yr,ys,key⟩ := (law y).mp hy
  exact ⟨r,s,⟨hr,gen.upward y r gy (sub _ hr) yr⟩,⟨hs,gen.upward y s gy (other _ hs) ys⟩,key⟩

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate ProjectionLaw_d / projectionLaw_m () in M using I, hE :=
  ⟪∀ w b δ X L S U W F G H K P Q, Formula.satisfies_isOmega_iff(w) → Grid_d(w,b,δ,X,L) →
    Cell_d(L,S,F,G) → Cell_d(L,U,H,K) → Cell_d(L,W,P,Q) → S ⊆ W → U ⊆ W → Split_d(S,U) →
    ∀ i B R C J D V, entry_sat_l(i,B,F) → entry_sat_l(i,R,G) →
      entry_sat_l(i,C,H) → entry_sat_l(i,J,K) → entry_sat_l(i,D,P) → entry_sat_l(i,V,Q) →
      Projects_d(B,R,C,J,D,V)⟫

noncomputable def projectionLaw : Sentence := ⟨projectionLaw_m,projectionLaw_m_freeClosed⟩

/-- Every dense subset of the product pulls back to a dense
subset of the upper forcing, in the ground model. -/
theoremₛ derives_projection : Derives ZFC projectionLaw := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  apply (projectionLaw_sat_l I C.1 η).mpr
  intro w b δ X L S U W F G H K P Q hw mat f g h sw uw dis i B R A T D V hb hr ha ht hd hv
  have tr := fork C hw mat f g h sw uw dis
  exact projects (apart C hw tr ((tr.upper.conditions.2.2 i).mpr ⟨D,hd⟩)
    B R A T D V hb hr ha ht hd hv)

end Matrix
end InfinitaryCombinatorics.CountableSupport
