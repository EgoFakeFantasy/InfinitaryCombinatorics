import Formalizations.UniversalNull.CylinderTransport
import Formalizations.UniversalNull.CellPass

/-! Use a fresh key as temporary space to expand one subcell to the
whole cell. The discarded part goes to the fresh key. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (space : prod X w P)
    (fam : Family_d pairs w P X F)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate RowKey_d / rowKey_m (k c Q P w) bound in M using I₀ :=
  ⟪∃ A, entry_sat_l(c,A,Q) ∧ ∃ n ∈ w, ∃ d ∈ P, keyTube_sat_l(w,P,k,n,d,A)⟫

include hw in
theoremₛ row_bound (fe : fin E) (row : CellRow_d pairs w P E Q) :
    ∃ l, M.mem l w ∧ ∀ c A, ent c A Q →
      ∃ k, M.mem k l ∧ ∃ n, M.mem n w ∧ ∃ d, M.mem d P ∧ KeyTube_d pairs w P k n d A := by
  let ρ := (((Definable.nilEnv w).push w).push P).push Q
  let φ : BinarySchema 3 := {code := closedₛ[rowKey_m_freeClosed] rowKey_m}
  have read c k : φ.denote ρ c k ↔ RowKey_d pairs k c Q P w :=
    readₛ rowKey_sat_l pairs Z.1 ((ρ.push c).push k)
  obtain_dep ⟨H,_,ff⟩ := row.1
  obtain_dep ⟨l,hl,bound⟩ := finite_threshold Z hw fe φ ρ (by
    intro c hc
    obtain_dep ⟨A,_,ca⟩ := ff.2.2 c hc
    obtain_dep ⟨k,hk,h⟩ := row.2.1 c A ca
    exact ⟨k,hk,(read c k).mpr ⟨A,ca,h⟩⟩)
  refine ⟨l,hl,?_⟩
  intro c A ca
  obtain_dep ⟨k,_,kl,ok⟩ := bound c (ff.input_mem_of_pairMember ca)
  obtain_dep ⟨B,cb,h⟩ := (read c k).mp ok
  exact ⟨k,kl,(ff.1.2 c B A cb ca) ▸ h⟩

include hw py space fam in
theoremₛ shrink_cell (hk : M.mem k w) (hl : M.mem l w) (kl : k ≠ l)
    (hn : M.mem n w) (hm : M.mem m w) (nm : M.MemberSubset n m) (dv : Agree_d M n d v) :
    ∃ f, M.mem f F ∧ Carries_d pairs w P f k m v k n d ∧
      (∀ x, M.mem x P → Agree_d M n d x → ¬ Agree_d M m v x → Point_d M f k x l x) ∧
      ∀ j x, M.mem j w → M.mem x P → j ≠ l → (j = k → ¬ Agree_d M n d x) →
        Point_d M f j x j x := by
  obtain_dep ⟨f,hf,send,idle⟩ := isolated_exchange Z hw py space fam hk hl kl hm hn v d
  obtain_dep ⟨g,hg,sym,sw,rest⟩ := symmetric_exchange Z hw py space fam hk hl kl hn hn d d
  obtain_dep ⟨N,hN,fp⟩ := (fam f).mp hf
  obtain_dep ⟨O,hO,gp⟩ := (fam g).mp hg
  obtain_dep ⟨L,hL,h,hp,comp⟩ := compose_pieces Z hw py space hN hO fp gp
  have flipKey x (hx : M.mem x P) (dx : Agree_d M n d x) : Point_d M g k x l x := by
    obtain_dep ⟨t,ht,tx⟩ := strip Z hw py dx
    exact sw x x hx hx ⟨t,ht,tx,tx⟩
  refine ⟨h,(fam h).mpr ⟨L,hL,hp⟩,?_,?_,?_⟩
  · intro x hx y hy rep
    obtain_dep ⟨t,ht,tx,ty⟩ := rep
    obtain_dep ⟨r,s,rx,sy,rs⟩ := flipKey y hy ty.1
    exact (comp k x k y).mpr
      ⟨l,y,send x y hx hy ⟨t,ht,tx,ty⟩,s,r,sy,rx,sym r s rs⟩
  · intro x hx dx out
    exact (comp k x l x).mpr ⟨k,x,idle k x hk hx kl (fun _ => out),flipKey x hx dx⟩
  intro j x hj hx jl out
  exact (comp j x j x).mpr ⟨j,x,idle j x hj hx jl (fun e ag => out e (link dv (trim nm ag))),
    rest j x hj hx jl out⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
