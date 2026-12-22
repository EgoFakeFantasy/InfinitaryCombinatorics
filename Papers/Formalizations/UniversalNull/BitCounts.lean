import Formalizations.UniversalNull.BitSelection

/-! Pulling back along an injection of bit positions preserves and reflects every dyadic clopen bound. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)

variable (inj : M.IsSetInjectionFromTo pairs f w w)
include inj

theoremₛ bit_write (sub : M.MemberSubset y w) :
    ∃ x, BitRange_d M f y x ∧ BitRead_d M w f x y := by
  obtain_dep ⟨x,rng⟩ := bit_range Z inj.1 y
  refine ⟨x,rng,sub,?_⟩
  intro i j ij
  refine ⟨?_,fun h => (rng j).mpr ⟨i,h,ij⟩⟩
  intro h
  obtain_dep ⟨k,hk,kj⟩ := (rng j).mp h
  exact inj.2 k i j kj ij ▸ hk

theoremₛ bit_words (nw : M.MemberSubset n w) (rng : BitRange_d M f n D)
    (wa : Words_d M n X A) (wb : Words_d M D Y B)
    (hit : ∀ x y, M.MemberSubset x D → BitRead_d M w f x y → (M.mem x Y ↔ M.mem y X)) :
    card A B ∧ card B A := by
  have sub {x y} (xd : M.MemberSubset x D) (a : BitRead_d M w f x y) :
      M.MemberSubset y n := by
    intro i h
    obtain_dep ⟨j,_,ij⟩ := inj.1.2.2 i (a.1 i h)
    obtain_dep ⟨k,hk,kj⟩ := (rng j).mp (xd j ((a.2 i j ij).mpr h))
    exact inj.2 k i j kj ij ▸ hk
  obtainₛ h,map,graph := ⟪x ∈ B ↦ y ∈ A | bitRead_sat_l(w,f,x,y)⟫ using pairs
  case total => exact fun x _ => bit_read Z inj.1 x
  case unique => exact fun _ _ _ _ => bit_unique Z inj.1
  case bound =>
    intro x y hx a
    obtain ⟨hy,xd⟩ := (wb x).mp hx
    exact (wa y).mpr ⟨(hit x y xd a).mp hy,sub xd a⟩
  have eq : M.Equinumerous pairs B A := by
    refine ⟨h,⟨map,?_⟩,?_⟩
    · intro x u y xy uy
      obtain ⟨hx,a⟩ := (graph x y).mp xy
      obtain ⟨hu,b⟩ := (graph u y).mp uy
      apply Z.1.eq_of_same_members
      intro j
      by_cases hj : M.mem j D
      · obtain_dep ⟨i,_,ij⟩ := (rng j).mp hj
        exact (a.2 i j ij).trans (b.2 i j ij).symm
      exact iff_of_false (fun e => hj (((wb x).mp hx).2 j e))
        (fun e => hj (((wb u).mp hu).2 j e))
    intro y hy
    obtain ⟨hX,yn⟩ := (wa y).mp hy
    obtain_dep ⟨x,rx,a⟩ := bit_write Z inj (fun i e => nw i (yn i e))
    have xd : M.MemberSubset x D := by
      intro j hj
      obtain_dep ⟨i,hi,ij⟩ := (rx j).mp hj
      exact (rng j).mpr ⟨i,yn i hi,ij⟩
    have hx := (wb x).mpr ⟨(hit x y xd a).mpr hX,xd⟩
    exact ⟨x,hx,(graph x y).mpr ⟨hx,a⟩⟩
  obtain_dep ⟨g,hg⟩ := eq.symm zf pairs
  obtain_dep ⟨j,hj⟩ := eq
  exact ⟨⟨g,hg.1⟩,j,hj.1⟩

include hw py in
theoremₛ bit_tiny (hk : M.mem k w) (pre : BitPull_d M w P f X Y)
    (cx : Clopen_d M w P X) : Tiny_d pairs w k X ↔ Tiny_d pairs w k Y := by
  obtain_dep ⟨n,hn,dec⟩ := cx.2
  have nw := (hw.isOrdinal kp).transitive.memberSubset hn
  have small : fin n := ⟨n,hn,refl Z n⟩
  obtain_dep ⟨D,rng⟩ := bit_range Z inj.1 n
  have dw := bit_range_sub Z inj.1 rng
  have fd := bit_range_fin Z hw inj.1 nw small rng
  obtain_dep ⟨A,wa⟩ := words Z n X
  obtain_dep ⟨B,wb⟩ := words Z D Y
  obtainₛ U,pu := ⟪𝒫(n)⟫
  obtainₛ V,pv := ⟪𝒫(D)⟫
  obtainₛ E,pe := ⟪𝒫(k)⟫
  obtainₛ F,ea := ⟪E × A⟫ using pairs
  obtainₛ G,eb := ⟪E × B⟫ using pairs
  obtain ⟨ab,ba⟩ := bit_words Z inj nw rng wa wb (fun x _ xd =>
    bit_hit Z inj.1 pre ((py x).mpr fun i e => dw i (xd i e)))
  obtain ⟨uv,vu⟩ := bit_words Z inj nw rng (cube py nw pu) (cube py dw pv)
    (fun x y xd a => iff_of_true ((py x).mpr fun i e => dw i (xd i e)) ((py y).mpr a.1))
  have fe := small_words Z hw hk pe
  have u := cost_at_bits Z hw py small nw fe dec pu wa
  have v := cost_at_bits Z hw py fd dw fe (bit_decides Z py inj.1 nw rng pre dec) pv wb
  exact ⟨fun h => ⟨E,pe,v.mpr ⟨G,eb,trans Z
      (up Z (weaker Z (u.mp (cost_at Z h pe)) (refl Z E) ba) eb) uv⟩⟩,
    fun h => ⟨E,pe,u.mpr ⟨F,ea,trans Z
      (up Z (weaker Z (v.mp (cost_at Z h pe)) (refl Z E) ab) ea) vu⟩⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
