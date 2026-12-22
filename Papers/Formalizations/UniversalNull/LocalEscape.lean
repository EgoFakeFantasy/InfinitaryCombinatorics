import Formalizations.UniversalNull.SlotTruth

/-! A single old family defeats every new slalom. In this lemma no
countability or distributivity of the forcing is assumed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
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
open Birth Guardrail.Prediction
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate OldEscape_d / oldEscape_m (A w) bound in M using I₀ :=
  ⟪(∀ g ∈ A, Formula.satisfies_isFunctionFromTo_iff(g,w,w)) ∧
    ∀ s, (∀ n ∈ w, ∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X,n) ∧
      ∀ i ∈ w, entry_sat_l(n,i,s) → i ∈ X) →
      ∃ g ∈ A, ∀ k ∈ w, ∃ n ∈ w, n ∉ k ∧ ∃ i ∈ w,
        entry_sat_l(n,i,g) ∧ ¬ entry_sat_l(n,i,s)⟫

variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (hw : M.IsOmega w) (ord : Cond_order_d M D V D) (hb : M.mem b D)
  (top : ∀ p, M.mem p D → ent p b V)
  (panel : DirectedPanel_d M D V J F) (tr : Trials_d pairs w J I L)
  (pos : Positive_d pairs w D D L F)
  {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
local_alias "N₀" => extension_l M zf D V D Ω
variable (e : M.Domain → (N₀).Domain)
    (chk : ∀ x d, Check_d M b x d → Qval_d M D V D Ω d (e x))
    (all : ∀ x y, y ∈ e x ↔ ∃ t, M.mem t x ∧ e t = y)
    (inj : Function.Injective e)
local_alias "ez" => preserves_zfc_l ord Z gen

include Z enum onto hw ord hb top panel tr pos gen chk all inj in
theoremₛ old_escape (space : M.IsFunctionSpace pairs A w w) :
    OldEscape_d (pairing ez) (e A) (e w) := by
  constructor
  · intro y hy
    obtain_dep ⟨g,hg,rfl⟩ := (all A y).mp hy
    exact image_function_l e inj all ((space g).mp hg)
  intro Y limit
  obtain_dep ⟨s,ns,vs⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := Ω) Y
  obtain_dep ⟨a,cw,_⟩ := zf_check_l M zf hb w
  let ρ := ((Definable.nilEnv D).push a).push s
  let ξ := ((Definable.nilEnv (e D)).push (e w)).push Y
  have val : ∀ i, Qval_d M D V D Ω (ρ.bound i) (ξ.bound i) :=
    Fin.cases vs (Fin.cases (chk w a cw) (fun i => i.elim0))
  obtain_dep ⟨t,gt,hold⟩ := (forcing_closed_truth_l zf ord gen rowLimit_m
    rowLimit_m_freeClosed ρ ξ val).mpr ((rowLimit_sat_l (pairing ez) (ez).1 ξ).mpr limit)
  have cap := forced_limit Z enum onto hw ord hb top ns cw (gen.proper t gt).1 hold
  obtain_dep ⟨g,fg,skip⟩ := avoid_heavy Z hw ord panel tr cap
  refine ⟨e g,(all A _).mpr ⟨g,(space g).mpr fg,rfl⟩,?_⟩
  intro j hj
  obtain_dep ⟨k,hk,rfl⟩ := (all w j).mp hj
  apply Classical.byContradiction
  intro miss
  have tail : TailHit_d N₀ Y (e g) (e w) (e k) := fun n hn late i hi ni =>
    Classical.byContradiction fun absent => miss ⟨n,hn,late,i,hi,ni,absent⟩
  obtain_dep ⟨c,cg,_⟩ := zf_check_l M zf hb g
  obtain_dep ⟨d,ck,_⟩ := zf_check_l M zf hb k
  let ρ₀ := ((((Definable.nilEnv D).push d).push a).push c).push s
  let η := ((((Definable.nilEnv (e D)).push (e k)).push (e w)).push (e g)).push Y
  have vals : ∀ i, Qval_d M D V D Ω (ρ₀.bound i) (η.bound i) :=
    Fin.cases vs (Fin.cases (chk g c cg) (Fin.cases (chk w a cw)
      (Fin.cases (chk k d ck) (fun i => i.elim0))))
  obtain_dep ⟨r,gr,claim⟩ := (forcing_closed_truth_l zf ord gen tailHit_m
    tailHit_m_freeClosed ρ₀ η vals).mpr ((tailHit_sat_l N₀ (ez).1 η).mpr tail)
  obtain_dep ⟨p,gp,pt,pr⟩ := gen.directed t r gt gr
  refine no_tail Z enum onto hw ord hb top pos fg skip (gen.proper p gp).1 pt hk ?_ ns
  intro U G up N j check X vx
  let ξ' := ((((Definable.nilEnv (j D)).push (j k)).push (j w)).push (j g)).push X
  have other : ∀ i, Qval_d M D V D U (ρ₀.bound i) (ξ'.bound i) :=
    Fin.cases vx (Fin.cases (check g c cg) (Fin.cases (check w a cw)
      (Fin.cases (check k d ck) (fun i => i.elim0))))
  exact (tailHit_sat_l N (preserves_zfc_l ord Z G).1 ξ').mp
    ((forcing_closed_truth_l zf ord G tailHit_m tailHit_m_freeClosed ρ₀ ξ' other).mp
      ⟨r,G.upward p r up (gen.proper r gr).1 pr,claim⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
