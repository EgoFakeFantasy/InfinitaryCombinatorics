import Formalizations.UniversalNull.MarkView
import Formalizations.UniversalNull.MarkedImage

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable (ou : Cond_order_d M U T U) (pg : Projection_d pairs U T D V g)
    (nt : Name_d M D t) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "liveC" => Accepted M f
local_alias "liveU" => Accepted M g
variable (pq : Projection_d pairs P O D V q)
local_alias "liveP" => Accepted M q
variable {Λ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate PlanTest_d / planTest_m (H w U T C S P O J Λ) bound in M using I₀ :=
  ⟪planOn_sat_l(w,U,T,C,S,P,O,J,H) ∧ marked_sat_l(S,H,Λ)⟫

def planChoice : UnarySchema 9 := {code := closedₛ[planTest_m_freeClosed] planTest_m}

def CanPlan (w b U T g C S f P O q J Λ : M.Domain) : Prop :=
  ∀ Ω, ∀ gen : Generic_d M D V D Ω, ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ U', (∀ y, (atD Ω).mem y U' ↔ ∃ u, M.mem u U ∧ liveU Ω u ∧ e u = y) →
    ∀ C', (∀ y, (atD Ω).mem y C' ↔ ∃ p, M.mem p C ∧ liveC Ω p ∧ e p = y) →
    ∀ P', (∀ y, (atD Ω).mem y P' ↔ ∃ p, M.mem p P ∧ liveP Ω p ∧ e p = y) →
    ∃ H', PlanOn_d (interp (ezD gen)) (e w) U' (e T) C' (e S) P' (e O) (e J) H' ∧
      Marked_d (atD Ω) (e S) H' (e Λ)

include pr hb pg pq in
theoremₛ choose_plan (ready : CanPlan Z od w b U T g C S f P O q J Λ) :
    ∃ t, Name_d M D t ∧ PlanView Z od w b U T g C S f P O q J t ∧
      MarkView Z b S t Λ (D := D) (V := V) := by
  obtain_dep ⟨W,nw⟩ := fibre_name Z pg hb
  obtain_dep ⟨X,nx⟩ := fibre_name Z pr hb
  obtain_dep ⟨B,nb⟩ := fibre_name Z pq hb
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf hb T
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb S
  obtain_dep ⟨o,co,no,_⟩ := zf_check_l M zf hb O
  obtain_dep ⟨j,cj,nj,_⟩ := zf_check_l M zf hb J
  obtain_dep ⟨r,cr,nr,_⟩ := zf_check_l M zf hb Λ
  let ρ : Env M 9 := ⟨Surface.sp_cons a (Surface.sp_cons W (Surface.sp_cons l (Surface.sp_cons X (Surface.sp_cons s (Surface.sp_cons B (Surface.sp_cons o (Surface.sp_cons j (Surface.sp_cons r (Fin.elim0))))))))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases na (Fin.cases nw.1 (Fin.cases nl (Fin.cases nx.1 (Fin.cases ns (Fin.cases nb.1 (Fin.cases no (Fin.cases nj (Fin.cases nr (fun i => i.elim0)))))))))
  obtain_dep ⟨t,nt,pick⟩ := choose_value Z od planChoice ρ names
  have result Ω (gs : Generic_d M D V D Ω) (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e)
      (inj : Function.Injective e) (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
      (U' C' P' H') (vw : valD Ω W U') (vx : valD Ω X C') (vb : valD Ω B P') (vt : valD Ω t H') :
      PlanOn_d (interp (ezD gs)) (e w) U' (e T) C' (e S) P' (e O) (e J) H' ∧
        Marked_d (atD Ω) (e S) H' (e Λ) := by
    have ez := ezD gs
    let η : Env (atD Ω) 9 := ⟨Surface.sp_cons (e w) (Surface.sp_cons U' (Surface.sp_cons (e T) (Surface.sp_cons C' (Surface.sp_cons (e S) (Surface.sp_cons P' (Surface.sp_cons (e O) (Surface.sp_cons (e J) (Surface.sp_cons (e Λ) (Fin.elim0))))))))),fun _ => H'⟩
    have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
      Fin.cases (chk _ _ ca) (Fin.cases vw (Fin.cases (chk _ _ cl) (Fin.cases vx (Fin.cases (chk _ _ cs) (Fin.cases vb (Fin.cases (chk _ _ co) (Fin.cases (chk _ _ cj) (Fin.cases (chk _ _ cr) (fun i => i.elim0)))))))))
    have read Y : Formula.satisfies (η.push Y) planChoice.code.erase ↔
        PlanOn_d (interp ez) (e w) U' (e T) C' (e S) P' (e O) (e J) Y ∧ Marked_d (atD Ω) (e S) Y (e Λ) := by
      have eq : planChoice.code.erase = planTest_m :=
        Definitional.ClosedFormula.erase_of_open planTest_m planTest_m_freeClosed
      rw [eq]
      exact planTest_sat_l (interp ez) ez.1 (ZFC.models_zf_l ez) (η.push Y)
    obtain_dep ⟨Y,good⟩ := ready Ω gs e chk inj full _
      (rating_domain Z od gs hb e chk (fun _ _ h => pg.1.input_mem_of_pairMember h) nw vw) _
      (rating_domain Z od gs hb e chk (fun _ _ h => pr.1.input_mem_of_pairMember h) nx vx) _
      (rating_domain Z od gs hb e chk (fun _ _ h => pq.1.input_mem_of_pairMember h) nb vb)
    exact (read _).mp (pick _ gs η vals _ vt ⟨Y,(read Y).mpr good⟩)
  refine ⟨t,nt,?_,?_⟩
  · intro Ω gs e chk inj full U' dst C' src P' old H' vt
    obtain_dep ⟨Y,vw⟩ := name_value_l (R := V) (z := D) (U := Ω) nw.1
    obtain_dep ⟨Z₀,vx⟩ := name_value_l (R := V) (z := D) (U := Ω) nx.1
    obtain_dep ⟨A,vb⟩ := name_value_l (R := V) (z := D) (U := Ω) nb.1
    have ez := ezD gs
    have h1 : Y = U' := ez.1.eq_of_same_members _ _ fun y => (rating_domain Z od gs hb e chk
      (fun _ _ h => pg.1.input_mem_of_pairMember h) nw vw y).trans (dst y).symm
    have h2 : Z₀ = C' := ez.1.eq_of_same_members _ _ fun y => (rating_domain Z od gs hb e chk
      (fun _ _ h => pr.1.input_mem_of_pairMember h) nx vx y).trans (src y).symm
    have h3 : A = P' := ez.1.eq_of_same_members _ _ fun y => (rating_domain Z od gs hb e chk
      (fun _ _ h => pq.1.input_mem_of_pairMember h) nb vb y).trans (old y).symm
    subst Y Z₀ A
    exact (result Ω gs e chk inj full _ _ _ _ vw vx vb vt).1
  intro Ω gs e chk inj full H' vt
  obtain_dep ⟨_,vw⟩ := name_value_l (R := V) (z := D) (U := Ω) nw.1
  obtain_dep ⟨_,vx⟩ := name_value_l (R := V) (z := D) (U := Ω) nx.1
  obtain_dep ⟨_,vb⟩ := name_value_l (R := V) (z := D) (U := Ω) nb.1
  exact (result Ω gs e chk inj full _ _ _ _ vw vx vb vt).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
