import MatrixLimit
import MatrixRecode

/-! Internal formulas for a pair of rows with arbitrary iterands. -/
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

noncomputable def preBody : Formula 1 2 := preord_m .newest (.bound 1)
theorem preClosed : preBody.FreeClosed := preord_m_freeClosed _ _ rfl rfl

variable (M : Structure.{u}) in
attribute [local simp] preClosed in
set_predicate PreCheck_d / preCheck_m (B R b A T) in M
    using (2 : Nat), preBody, preClosed satisfies preCheck_read_l :=
  ⟪force_at_anchor_sat_l(rowₛ[A,T],B,R,B,b,T)⟫

theoremₛ preCheck_sat_l (M : Structure.{u}) (hE : Extensional M) {n}
    (ρ : Env M n) (B R b A T : Term n) :
    Formula.satisfies ρ (preCheck_m B R b A T) ↔
      Forces_d M (B.eval ρ) (R.eval ρ) (B.eval ρ) preBody
        (ord_env_l M (A.eval ρ) (T.eval ρ)) (b.eval ρ) := by
  simp only [preCheck_read_l M hE,PreCheck_d]
  apply forces_env_l hE preBody preClosed
  exact Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))

section
variable (M : Structure.{u})

/-- Raw data of a successor in the given presentation. -/
set_predicate Step_d / step_m (i b B R A T t W E I) in M :=
  ⟪name_sat_l(B,T) ∧ preCheck_sat_l(B,R,b,A,T) ∧
    ∃ C J, two_step_sat_l(B,R,B,b,A,T,W,C,J) ∧ row_repr_sat_l(i,t,C,J,E,I)⟫

/- One may leave the lower row unchanged at a coordinate. This
covers both late starts and iterands restricted to an upper cone. -/
variable (ψ : UnarySchema 4) in
set_predicate Adjacent_d / adjacent_m (i b B R D V E I X Y) in M using ψ :=
  ⟪(E = B ∧ I = R) ∨
    ∃ A T P S t W U, Step_d(i,b,B,R,A,T,t,W,E,I) ∧ Step_d(i,b,D,V,P,S,t,U,X,Y) ∧
      W ⊆ U ∧ RelTest_d(B,D,V,A,T,P,S)⟫

variable (ψ : UnarySchema 4) in
set_predicate Along_d / along_m (δ b F G H K) in M using ψ :=
  ⟪∀ i j, j ∈ δ → Formula.satisfies_isSuccessor_iff(j,i) →
    ∀ B R D V E I X Y, entry_sat_l(i,B,F) → entry_sat_l(i,R,G) → entry_sat_l(i,D,H) →
    entry_sat_l(i,V,K) → entry_sat_l(j,E,F) → entry_sat_l(j,I,G) → entry_sat_l(j,X,H) →
    entry_sat_l(j,Y,K) → Complete_d(B,R,D,V) → Adjacent_d(i,b,B,R,D,V,E,I,X,Y)⟫
end

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) (k : Bool) in
set_predicate Rows_d / rows_m (w δ b F G) in M using k, I, hE :=
  ⟪row_system_sat_l(δ,F,G,b) ∧ row_system_supp_sat_l(w,F)⟫

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    (k : Bool) (ψ : UnarySchema 4) in
set_predicate Coherence_d / coherence_m () in M using I, hE, k, ψ :=
  ⟪∀ w δ b F G H K, Formula.satisfies_isOmega_iff(w) →
    Rows_d(w,δ,b,F,G) → Rows_d(w,δ,b,H,K) → Along_d(δ,b,F,G,H,K) →
    ∀ γ ∈ δ, Column_d(F,G,H,K,γ)⟫

end Matrix
end InfinitaryCombinatorics.CountableSupport
