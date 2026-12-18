import GuardrailConclusion

/-! Coordinatewise ground selectors and the sequence read at a root coordinate. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
open Matrix Submatrix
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
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
section
variable (M : Structure.{u})

set_predicate Static_d / static_m (δ P A C) in M :=
  ⟪∀ i ∈ δ, ∀ z ∈ P, ∀ c, Allows_d(C,i,z,c) ↔ entry_sat_l(z,c,A)⟫

set_predicate Mono_d / mono_m (A c f) in M :=
  ⟪∀ k z, entry_sat_l(k,z,f) → entry_sat_l(z,c,A)⟫

set_predicate Fades_d / fades_m (w P S y) in M :=
  ⟪∃ n ∈ w, ∀ k ∈ w, n ∈ k → ∀ z ∈ P, ¬ Bounding.mark_sat_l(S,y,k,z)⟫
end

section
variable (I₀ : kpair_convention_l.Interpretation M)

/-- Pick a label for each *ground* monochromatic sequence. All
other entries of W can be ignored. -/
set_predicate Selector_d / selector_m (w H P Y A W) in M using I₀ :=
  ⟪∀ h ∈ H, ∀ f, Formula.satisfies_isFunctionFromTo_iff(f,w,P) →
    ∀ c ∈ Y, Mono_d(A,c,f) →
    ∃ z ∈ P, Bounding.mark_sat_l(W,h,f,z) ∧ entry_sat_l(z,c,A) ∧
      ∀ u ∈ P, Bounding.mark_sat_l(W,h,f,u) → Formula.satisfies_extensionalEq_iff_eq(z,u)⟫

set_predicate Line_d / line_m (w P b y i f) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,w,P) ∧
    ∀ k z, entry_sat_l(k,z,f) → Label_d(b,y,i,k,z)⟫
end

include Z in
theoremₛ constant_palette (δ : M.Domain) (paint : func A P Y) :
    ∃ C, Static_d M δ P A C ∧ Palette_d M δ P Y C := by
  obtainₛ B,box := ⟪δ × P⟫ using pairs
  obtainₛ S,un := ⟪B ∪ Y⟫
  obtainₛ C,_rel,law := ⟪v, c ∈ S | ∃ i z, kpair_sat_l(v,i,z) ∧ entry_sat_l(z,c,A)⟫ using pairs
  have static : Static_d M δ P A C := by
    intro i hi z hz c
    constructor
    · rintro ⟨v,tag,vc⟩
      obtain_dep ⟨_,_,j,u,key,uc⟩ := (law v c).mp vc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
      exact uc
    intro zc
    obtain_dep ⟨v,tag⟩ := (pairs).total i z
    exact ⟨v,tag,(law v c).mpr ⟨(un v).mpr (.inl ((box v).mpr ⟨i,hi,z,hz,tag⟩)),
      (un c).mpr (.inr (paint.output_mem_of_pairMember zc)),i,z,tag,zc⟩⟩
  refine ⟨C,static,fun i hi z hz => ?_⟩
  obtain_dep ⟨c,hc,zc⟩ := paint.2.2 z hz
  exact ⟨c,hc,(static i hi z hz c).mpr zc⟩

theoremₛ line_unique (rows : Rows_d pairs w b P δ E) (seq : func y w E)
    (l : Line_d pairs w P b y i f) (r : Line_d pairs w P b y i g) : f = g := by
  have sub {f g} (a : Line_d pairs w P b y i f) (d : Line_d pairs w P b y i g) :
      M.MemberSubset f g := by
    intro v hv
    obtain_dep ⟨k,z,tag⟩ := a.1.1.1 v hv
    have kz : ent k z f := ⟨v,tag,hv⟩
    obtain_dep ⟨u,_,ku⟩ := d.1.2.2 k (a.1.input_mem_of_pairMember kz)
    have same := label_unique Z rows seq (a.2 k z kz) (d.2 k u ku)
    subst u
    obtain_dep ⟨t,key,ht⟩ := ku
    exact (kpair_unique_l M Z.1 key tag) ▸ ht
  exact Z.1.eq_of_same_members f g fun v => ⟨sub l r v,sub r l v⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
