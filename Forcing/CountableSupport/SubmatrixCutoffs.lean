import ConeUpset
import SubmatrixWitness

/-! A name for all cutoffs of a single challenge. -/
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
variable (M : Structure.{u}) (ψ : BinarySchema 1)

set_predicate Tail_d / tail_m (c S E F x i) in M using ψ :=
  ⟪∀ j ∈ S, entry_sat_l(i,j,E) → ∀ y, entry_sat_l(j,y,F) → FormulaAt_d(c,x,y)⟫

set_predicate Cutoffs_d / cutoffs_m (c S E F x A) in M using ψ :=
  ⟪∀ i ∈ S, i ∈ A ↔ Tail_d(c,S,E,F,x,i)⟫
end

include Z in
theoremₛ cutoffs (ψ : BinarySchema 1) (c S E F x : M.Domain) :
    ∃ A, Cutoffs_d M ψ c S E F x A := by
  obtainₛ A,mem := ⟪i ∈ S | Tail_d[ψ] (c,S,E,F,x,i)⟫
  exact ⟨A,fun i hi => (mem i).trans ⟨And.right,fun h => ⟨hi,h⟩⟩⟩

theoremₛ rising {ψ : BinarySchema 1} (pre : Preord_d M S E)
    (sol : Solution_d pairs ψ c N L S E F) (sub : M.MemberSubset x N)
    (ok : Cutoffs_d M ψ c S E F x A) :
    Cones.Rising_d M S E A := by
  obtain_dep ⟨X,Y,T,px,_,rep,fn,after⟩ := sol
  have hx := (px x).mpr sub
  obtain_dep ⟨i,hi,cut⟩ := after x hx
  refine ⟨⟨i,hi,(ok i hi).mpr ?_⟩,?_⟩
  · intro j hj ij y jy
    have hy := fn.output_mem_of_pairMember jy
    exact (rep x hx y hy).mp (cut j hj ij y hy jy)
  intro a ha b hb ab aa
  exact (ok b hb).mpr fun j hj bj =>
    (ok a ha).mp aa j hj (pre.2 a b j ha hb hj ab bj)

variable (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (O : order D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
include enum surj O hb top

theoremₛ cutoff_name (ψ : BinarySchema 1) (c S E : M.Domain)
    (nt : Name_d M D t) (nx : Name_d M D x) :
    ∃ A, Name_d M D A ∧
    ∀ H, Generic_d M D V D H →
      let K := extension_l M zf D V D H
      ∀ e : M.Domain → K.Domain,
        (∀ i t, Check_d M b i t → Qval_d M D V D H t (e i)) →
        (∀ i x, x ∈ e i ↔ ∃ z, M.mem z i ∧ e z = x) → Function.Injective e →
        ∀ F u a, Qval_d M D V D H t F → Qval_d M D V D H x u →
          Qval_d M D V D H A a → Cutoffs_d K ψ (e c) (e S) (e E) F u a := by
  obtain_dep ⟨d,cd,nd,_⟩ := zf_check_l M zf hb c
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb S
  obtain_dep ⟨r,cr,nr,_⟩ := zf_check_l M zf hb E
  let ρ := (⟨Surface.sp_cons x (Surface.sp_cons t (Surface.sp_cons r
    (Surface.sp_cons s (Surface.sp_cons d Fin.elim0)))),fun _ => D⟩ : Env M 5)
  let φ : UnarySchema 5 := ⟨.of_open
    (cutoffs_m ψ (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (cutoffs_m_freeClosed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)⟩
  have rel {K : Structure.{u}} (ez : K.Models ZFC) (ξ : Env K 5) (a : K.Domain) :
      φ.denote ξ a ↔ Cutoffs_d K ψ (ξ.bound 4) (ξ.bound 3) (ξ.bound 2)
        (ξ.bound 1) (ξ.bound 0) a := by
    exact (UnarySchema.read_open _ _ ξ a).trans (cutoffs_sat_l K ψ ez.1
      (ξ.push a) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
  obtain_dep ⟨A,na,ok⟩ := select Z enum surj O hb top φ ρ
    (Fin.cases nx (Fin.cases nt (Fin.cases nr (Fin.cases ns (Fin.cases nd
      (fun j => Fin.elim0 j)))))) (by
    intro H gen ξ _
    have ez := preserves_zfc_l O Z gen
    obtain_dep ⟨a,h⟩ := cutoffs ez ψ (ξ.bound 4) (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
    exact ⟨a,(rel ez ξ a).mpr h⟩)
  refine ⟨A,na,fun H gen e chk _ _ F u a vf vu va => ?_⟩
  let ξ := (⟨Surface.sp_cons u (Surface.sp_cons F (Surface.sp_cons (e E)
    (Surface.sp_cons (e S) (Surface.sp_cons (e c) Fin.elim0)))),
    fun _ => e D⟩ : Env (extension_l M zf D V D H) 5)
  exact (rel (preserves_zfc_l O Z gen) ξ a).mp (ok H gen ξ
    (Fin.cases vu (Fin.cases vf (Fin.cases (chk E r cr) (Fin.cases (chk S s cs)
      (Fin.cases (chk c d cd) (fun j => Fin.elim0 j)))))) a va)

end Submatrix
end InfinitaryCombinatorics.CountableSupport
