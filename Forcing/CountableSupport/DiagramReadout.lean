import DiagramIdentities

/-! All ten values at once, and extraction from the checked forcing assertions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
variable {θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ : M.Domain}
local_alias "order" => Cond_order_d M
variable {Ω : M.Domain → Prop}
local_alias "large" => extension_l M zf D V D Ω

variable (I : kpair_convention_l.Interpretation M) in
/-- Repeated arguments give add(ℳ) = 𝔟 and cof(ℳ) = 𝔡.
All ten entries, and the continuum, refer to the same model. -/
set_predicate Chart_d / chart_m (w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ ∃ P S X,
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(γ,P) ∧
    CantorMass.spectrum_sat_l(w,P,ℓ₇,ℓ₅,ℓ₄,ℓ₆) ∧
    BaireCategory.spectrum_sat_l(w,S,X,ℓ₃,ℓ₀,ℓ₁,ℓ₂) ∧
    Values.unbLeast_sat_l(w,ℓ₃) ∧ Values.domLeast_sat_l(w,ℓ₂)⟫

theoremₛ chart (params : Layout_d pairs w N c h)
    (bv : M.MemberSubset ℓ₃ ℓ₀) (nd : M.MemberSubset ℓ₁ ℓ₂)
    (ct : Continuum_d pairs w γ)
    (g₀ : Values_d pairs difference w N N ℓ₁ ℓ₀)
    (g₂ : Values_d pairs domination w N N ℓ₃ ℓ₂)
    (g₄ : Values_d pairs avoidance c N w ℓ₅ ℓ₄)
    (g₆ : Values_d pairs localization h N N ℓ₇ ℓ₆) :
    Chart_d pairs w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ := by
  obtain_dep ⟨hw,P,py,size⟩ := ct
  obtain_dep ⟨S,X,space⟩ := BaireCategory.universe_exists Z hw
  have bd := (bd_iff Z hw params.2.1).mp g₂
  obtain ⟨non,cov⟩ := (category_iff Z hw params.2.1 space).mp g₀
  exact ⟨hw,P,S,X,py,size,(null_iff Z params py).mp ⟨g₄,g₆⟩,
    category Z hw space py size bv nd bd non cov,bd⟩

variable (O : order D V D) (gen : Generic_d M D V D Ω)
    (e : M.Domain → (large).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include O gen chk full inj
variable (C₀ : (large).Models ZFC)
include C₀
local_alias "op" => kpair_interpretation_l (large) (And.left C₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C₀)))


omit inj full in
theoremₛ read_values {ψ : BinarySchema 1} (gb : Ω b)
    (all : ForcesValues_d (M := M) ψ D V b c N L S E) :
    Values_d (op) ψ (e c) (e N) (e L) (e S) (e E) := by
  have hb := (gen.proper b gb).1
  obtain_dep ⟨a,ca,_⟩ := zf_check_l M zf hb c
  obtain_dep ⟨n,cn,_⟩ := zf_check_l M zf hb N
  obtain_dep ⟨l,cl,_⟩ := zf_check_l M zf hb L
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb S
  obtain_dep ⟨r,cr,_⟩ := zf_check_l M zf hb E
  have force := all a n l s r ca cn cl cs cr
  let ρ := (⟨Surface.sp_cons r (Surface.sp_cons s (Surface.sp_cons l (Surface.sp_cons n
    (Surface.sp_cons a Fin.elim0)))),fun _ => D⟩ : Env M 5)
  let ξ := (⟨Surface.sp_cons (e E) (Surface.sp_cons (e S) (Surface.sp_cons (e L)
    (Surface.sp_cons (e N) (Surface.sp_cons (e c) Fin.elim0)))),fun _ => e D⟩ : Env (large) 5)
  have sat := (forcing_closed_truth_l (ZFC.models_zf_l Z) O gen
    (values_m ψ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (values_m_freeClosed ψ _ _ _ _ _ rfl rfl rfl rfl rfl) ρ ξ
    (Fin.cases (chk E r cr) (Fin.cases (chk S s cs) (Fin.cases (chk L l cl)
      (Fin.cases (chk N n cn) (Fin.cases (chk c a ca) (fun j => Fin.elim0 j))))))).mp
    ⟨b,gb,force b hb (Matrix.nz Z hb)⟩
  exact (values_sat_l (op) ψ C₀.1 ξ (.bound 4) (.bound 3) (.bound 2)
    (.bound 1) .newest).mp sat

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
