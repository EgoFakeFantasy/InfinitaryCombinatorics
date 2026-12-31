import SmallSchema
import EDTransport

/-! Choose a guardrail-compatible code for any definably specified small ccc factor in the prefix extension. The original order need not come from the ground. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Small
open Eventual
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
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs

theoremₛ select_factor (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) {ψ₀ : BinarySchema 1}
    (kit : Kit_d pairs w γ μ θ P o Y A H W)
    (fixed₀ : Fixed_d pairs w b δ P Y A H W E T Q B)
    (hi : M.mem i δ) (ps : Plan_d M S)
    (seq : M.IsSequenceOfLength pairs S i) (term : Terminal_d pairs w b S i D V)
    (cp : Check_d M b P R) (ct : Check_d M b o t)
    (debts : Ledger_d pairs w i b t P D V H B L)
    (req : ∀ h, M.mem h H → ∀ X R U, Pick_d M L h X R U → Requests_d pairs w D V X R U)
    (ck : Check_d M b w k) (cm : Check_d M b θ m) (cy : Check_d M b A y)
    (input : Input_d M ψ₀ D V k m a) :
    ∃ x N, Install_d pairs w b t P H B S x ∧ key x R N t ∧ Stage_d M ψ₀ D V k m R t y a N := by
  have instance' := term
  obtain_dep ⟨j,F,G,_,it,hd,hv⟩ := instance'
  have row := it.1.stages i D V hd hv
  have name {v r} (c : Check_d M b v r) := check_name_l M (check_range_l M zf) row.base c
  let ρ₀ := ((((((Definable.nilEnv a).push k).push m).push R).push t).push y).push a
  let φ := requirement ψ₀
  have names : ∀ j, Name_d M D (ρ₀.bound j) :=
    Fin.cases input.1 (Fin.cases (name cy) (Fin.cases (name ct)
    (Fin.cases (name cp) (Fin.cases (name cm) (Fin.cases (name ck) (fun j => Fin.elim0 j))))))
  obtain_dep ⟨x,N,step,tag,force⟩ := choose_stage Z enum onto hw fixed₀ hi seq term cp ct
    debts req φ ρ₀ names (by
      intro Ω gen K₀ e chk full inj ez F' avail ξ₀ val
      have gb := at_top row.order row.base row.top gen
      have nat := image_omega_l (hEN := ez.1) e inj full zf
        (internal_foundation_l row.order zf gen) hw
        (fun X => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) X (e w))
      have ready := image_kit Z ez e inj full hw nat kit
      have spec := read_input Z (ψ₀ := ψ₀) (a := a) row.order gen gb e chk ez ck cm (val 0) input
      obtain_dep ⟨q,pr,tp,cc,ok,real⟩ := solution ez nat ready avail spec
      refine ⟨q,pr,tp,cc,ok,?_⟩
      have rel := requirement_iff ez ψ₀ ξ₀ q
      have ek : ξ₀.bound 5 = e w := qval_unique_l (val 5) (chk w k ck)
      have em : ξ₀.bound 4 = e θ := qval_unique_l (val 4) (chk θ m cm)
      have er : ξ₀.bound 3 = e P := qval_unique_l (val 3) (chk P R cp)
      have et : ξ₀.bound 2 = e o := qval_unique_l (val 2) (chk o t ct)
      have ey : ξ₀.bound 1 = e A := qval_unique_l (val 1) (chk A y cy)
      exact rel.mpr (by rw [ek,em,er,et,ey]; exact real))
  refine ⟨x,N,step,tag,?_⟩
  obtain_dep ⟨l,U,J,R',N',seq',term',tag',_,named,_⟩ := step
  obtain ⟨rfl,rfl,_⟩ := triple_unique tag tag'
  have eq := Z.1.eq_of_same_members i l fun s => (seq.2.2 s).trans (seq'.2.2 s).symm
  subst l
  obtain ⟨rfl,rfl⟩ := terminal_unique Z hw ps term term'
  exact force_solution Z enum onto row (name ck) (name cm) (name cp) (name ct)
    (name cy) input.1 named.2.1 force

variable (I₀ : kpair_convention_l.Interpretation M) (hE : Extensional M) (ψ₀ : BinarySchema 1) in
set_predicate StageLaw_d / stageLaw_m () in M using I₀,hE,ψ₀ :=
  ⟪∀ w γ μ θ b δ P o Y A H W E T Q B i S D V R t L k m y a,
    Formula.satisfies_isOmega_iff(w) →
    Kit_d(w,γ,μ,θ,P,o,Y,A,H,W) → Fixed_d(w,b,δ,P,Y,A,H,W,E,T,Q,B) →
    i ∈ δ → Plan_d(S) → Formula.satisfies_isSequenceOfLength_iff(S,i) →
    Terminal_d(w,b,S,i,D,V) → check_sat_l(b,P,R) → check_sat_l(b,o,t) →
    Ledger_d(w,i,b,t,P,D,V,H,B,L) →
    (∀ h ∈ H, ∀ X J K, Pick_d(L,h,X,J,K) → Requests_d(w,D,V,X,J,K)) →
    check_sat_l(b,w,k) → check_sat_l(b,θ,m) → check_sat_l(b,A,y) →
    Input_d(D,V,k,m,a) → ∃ x N, Install_d(w,b,t,P,H,B,S,x) ∧
      Matrix.Triple_d(x,R,N,t) ∧ Stage_d(D,V,k,m,R,t,y,a,N)⟫

noncomputable def stageLaw (ψ₀ : BinarySchema 1) : Sentence := ⟨stageLaw_m ψ₀,stageLaw_m_freeClosed _⟩

theoremₛ derives_stage (ψ₀ : BinarySchema 1) : Derives ZFC (stageLaw ψ₀) := by
  apply Values.derive_on_countable_grounds
  intro N C enum surj η
  apply (stageLaw_sat_l (pairing C) C.1 ψ₀ η).mpr
  intro w γ μ θ b δ P o Y A H W E T Q B i S D V R t L k m y a
  exact select_factor C enum surj (ψ₀ := ψ₀)

end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport
