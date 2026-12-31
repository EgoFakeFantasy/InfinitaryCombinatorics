import SubmatrixChoiceName
import SubmatrixTarget

/-! A single name for the cone in all generic extensions. -/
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
variable (I : kpair_convention_l.Interpretation M) (ψ : BinarySchema 1) in
set_predicate Solution_d / solution_m (a N L S E f) in M using I, ψ :=
  ⟪∃ X Y T, Formula.satisfies_isPowerSet_iff(X,N) ∧
    Formula.satisfies_isPowerSet_iff(Y,L) ∧ Represents_d(a,X,Y,T) ∧
    Cones.cone_sat_l(X,Y,T,S,E,f)⟫

def InAll (ψ : BinarySchema 1) (b D V c N L S E : M.Domain) : Prop :=
  ∀ H, Generic_d M D V D H →
    let K := extension_l M zf D V D H
    ∀ e : M.Domain → K.Domain,
      (∀ i t, Check_d M b i t → Qval_d M D V D H t (e i)) →
      (∀ i x, x ∈ e i ↔ ∃ z, M.mem z i ∧ e z = x) → Function.Injective e →
      ∀ ez : K.Models ZFC, RealCone_d (pairing ez) ψ (e c) (e N) (e L) (e S) (e E)

def Witness (ψ : BinarySchema 1) (b D V c N L S E t : M.Domain) : Prop :=
  ∀ H, Generic_d M D V D H →
    let K := extension_l M zf D V D H
    ∀ e : M.Domain → K.Domain,
      (∀ i t, Check_d M b i t → Qval_d M D V D H t (e i)) →
      (∀ i x, x ∈ e i ↔ ∃ z, M.mem z i ∧ e z = x) → Function.Injective e →
      ∀ ez : K.Models ZFC, ∀ F, Qval_d M D V D H t F →
        Solution_d (pairing ez) ψ (e c) (e N) (e L) (e S) (e E) F

variable (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (O : order D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
include enum surj O hb top

/-- Uniformize the whole cone before choosing names for its rows. -/
theoremₛ solution_name {ψ : BinarySchema 1} (all : InAll Z ψ b D V c N L S E) :
    ∃ t, Name_d M D t ∧ Witness Z ψ b D V c N L S E t := by
  obtain_dep ⟨c₀,hc₀,nc₀,_⟩ := zf_check_l M zf hb c
  obtain_dep ⟨n,hn,nn,_⟩ := zf_check_l M zf hb N
  obtain_dep ⟨l,hl,nl,_⟩ := zf_check_l M zf hb L
  obtain_dep ⟨s,hs,ns,_⟩ := zf_check_l M zf hb S
  obtain_dep ⟨r,hr,nr,_⟩ := zf_check_l M zf hb E
  let ρ := (⟨Surface.sp_cons r (Surface.sp_cons s (Surface.sp_cons l
    (Surface.sp_cons n (Surface.sp_cons c₀ Fin.elim0)))),fun _ => D⟩ : Env M 5)
  let φ : UnarySchema 5 := ⟨.of_open
    (solution_m ψ (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (solution_m_freeClosed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)⟩
  have rel {K : Structure.{u}} (ez : K.Models ZFC) (ξ : Env K 5) (F : K.Domain) :
      φ.denote ξ F ↔ Solution_d (pairing ez) ψ (ξ.bound 4) (ξ.bound 3) (ξ.bound 2)
        (ξ.bound 1) (ξ.bound 0) F := by
    exact (UnarySchema.read_open _ _ ξ F).trans (solution_sat_l (pairing ez) ψ ez.1
      (ξ.push F) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
  obtain_dep ⟨t,nt,ok⟩ := select Z enum surj O hb top φ ρ
    (Fin.cases nr (Fin.cases ns (Fin.cases nl (Fin.cases nn (Fin.cases nc₀ (fun j => Fin.elim0 j)))))) (by
    intro H gen ξ val
    have ez := preserves_zfc_l O Z gen
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen (at_top O hb top gen)
    obtain_dep ⟨X,Y,T,px,py,rep,F,cone⟩ := all H gen e chk full inj ez
    refine ⟨F,(rel ez ξ F).mpr ?_⟩
    have eqc : ξ.bound 4 = e c := qval_unique_l (val 4) (chk c c₀ hc₀)
    have eqN : ξ.bound 3 = e N := qval_unique_l (val 3) (chk N n hn)
    have eqL : ξ.bound 2 = e L := qval_unique_l (val 2) (chk L l hl)
    have eqS : ξ.bound 1 = e S := qval_unique_l (val 1) (chk S s hs)
    have eqE : ξ.bound 0 = e E := qval_unique_l (val 0) (chk E r hr)
    rw [eqc,eqN,eqL,eqS,eqE]
    exact ⟨X,Y,T,px,py,rep,cone⟩)
  refine ⟨t,nt,fun H gen e chk _ _ ez F vf => ?_⟩
  let ξ := (⟨Surface.sp_cons (e E) (Surface.sp_cons (e S) (Surface.sp_cons (e L)
    (Surface.sp_cons (e N) (Surface.sp_cons (e c) Fin.elim0)))),fun _ => e D⟩ : Env (extension_l M zf D V D H) 5)
  exact (rel ez ξ F).mp (ok H gen ξ
    (Fin.cases (chk E r hr) (Fin.cases (chk S s hs)
      (Fin.cases (chk L l hl) (Fin.cases (chk N n hn) (Fin.cases (chk c c₀ hc₀) (fun j => Fin.elim0 j)))))) F vf)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
