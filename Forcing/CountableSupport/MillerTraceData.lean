import TraceSuccessor
import TracePreservation

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α B R b A T t L C S D V N W E f H m : M.Domain}

variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
variable {χ I κ P : M.Domain}

variable {δ F G w v τ K u' c : M.Domain} {ρ : Env M 0}

variable (hE : Extensional M) (ψ : BinarySchema (0+4)) in
set_predicate StepCode_d / stepCode_m (ρ:assign[0] F G b β y) in M using hE, ψ :=
  ⟪∃ α B R D V A T t L C S p, Formula.satisfies_isSuccessor_iff(β, α) ∧
    entry_sat_l(α, B, F) ∧ entry_sat_l(α, R, G) ∧ entry_sat_l(β, D, F) ∧ entry_sat_l(β, V, G) ∧
    binary_pred_sat_l(consₛ(A, consₛ(b, consₛ(R, consₛ(B, ρ)))), T, t) ∧
    name_pool_sat_l(B, A, t, L) ∧ two_step_sat_l(B, R, B, b, A, T, L, C, S) ∧
    row_repr_sat_l(α, t, C, S, D, V) ∧ kpair_sat_l(y, A, p) ∧ kpair_sat_l(p, t, C)⟫

def Presentation (ψ : BinarySchema 4) (ρ : Env M 0) (F G b β y : M.Domain) : Prop :=
  ∃ α B R D V A T t L C S p, M.SuccessorOf β α ∧
    Entry_d M α B F ∧ Entry_d M α R G ∧ Entry_d M β D F ∧ Entry_d M β V G ∧
    names ψ ρ B R b A T t ∧ Name_pool_d M B A t L ∧ Two_step_d M B R B b A T L C S ∧
    Row_repr_d M α t C S D V ∧ KPair_d M y A p ∧ KPair_d M p t C

/-- Select on exactly those inputs which have witnesses. No
placeholder value is needed on the complement of the domain. -/
theorem select_partial {n} (φ : BinarySchema n) (η : Env M n)
    (rel : M.Domain → M.Domain → Prop) (law : ∀ i y, φ.denote η i y ↔ rel i y)
    (δ : M.Domain) :
    ∃ f, M.IsSetFunction pairs f ∧ ∀ i, M.mem i δ → (∃ y, rel i y) →
      ∃ y, Entry_d M i y f ∧ rel i y := by
  let θ : UnarySchema n := { code := closedₛ[φ.code.closed] .existsE φ.code.erase }
  obtain_dep ⟨X, sep⟩ := ZF.separation_exists_d zf θ η δ
  have dom β : M.mem β X ↔ M.mem β δ ∧ ∃ y, rel β y := by
    apply (sep β).trans
    apply and_congr Iff.rfl
    simpa only [θ, schema_eval, Formula.satisfies_exists_iff] using (exists_congr (law β))
  obtain_dep ⟨f, hf, total⟩ := select_class Z φ η _ law X (fun i hi => ((dom i).mp hi).2)
  exact ⟨f, hf, fun β hβ h => total β ((dom β).mpr ⟨hβ, h⟩)⟩

/-- Uniformize exactly on the set of stages having a presentation.
There is no demand for a successor code at zero or at any limit. -/
theorem step_selector (ψ : BinarySchema 4) (ρ : Env M 0) (δ F G b : M.Domain) :
    ∃ f, M.IsSetFunction pairs f ∧ ∀ β, M.mem β δ → (∃ y, Presentation ψ ρ F G b β y) →
      ∃ y, Entry_d M β y f ∧ Presentation ψ ρ F G b β y := by
  let η := ((ρ.push F).push G).push b
  let φ : BinarySchema 3 := {
    code := closedₛ[by exact stepCode_m_freeClosed _ _ _ _ _ _ _ (fun i => Fin.elim0 i) rfl rfl rfl rfl rfl]
      stepCode_m ψ Fin.elim0 (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law β y : φ.denote η β y ↔ Presentation ψ ρ F G b β y := by
    simp only [φ, schema_eval, stepCode_sat_l Z.1, StepCode_d, Presentation, names]
    refine exists_congr fun α => exists_congr fun B => exists_congr fun R =>
      exists_congr fun D => exists_congr fun V => exists_congr fun A => exists_congr fun T =>
      exists_congr fun t => exists_congr fun L => exists_congr fun C => exists_congr fun S =>
      exists_congr fun p => ?_
    rw [← row_rule_env_cons_l ρ B R b A]
    have empty : ρ.bound = (fun i => (Fin.elim0 i : Definitional.Term 5).eval ((η.push β).push y)) := funext (fun i => Fin.elim0 i)
    rw [empty]
    rfl
  exact select_partial Z φ η _ law δ

/-- Decode the selected successor presentation and recover its
coordinates in the prescribed hull. Both trace and splitting
masters need the very same row representation as the selector. -/
theorem read_presentation {θ : UnarySchema 2} (spec : Definable.Ordered.{u} θ)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema θ)) ρ δ F G)
    (hull : Hsub_d pairs ω χ I N)
    (fn : M.IsSetFunction pairs f) (nf : M.mem f N)
    (pick : ∀ β, M.mem β δ → (∃ y, Presentation (Definable.nameSchema θ) ρ F G b β y) →
      ∃ y, Entry_d M β y f ∧ Presentation (Definable.nameSchema θ) ρ F G b β y)
    {β D' V'} (bn : M.mem β N) (succ : M.SuccessorOf β α)
    (hb : Entry_d M α B F) (hr : Entry_d M α R G)
    (hd' : Entry_d M β D' F) (hv' : Entry_d M β V' G) :
    ∃ A T t L C S y p, names (Definable.nameSchema θ) ρ B R b A T t ∧
      Name_pool_d M B A t L ∧ Two_step_d M B R B b A T L C S ∧ Row_repr_d M α t C S D' V' ∧
      Entry_d M β y f ∧ KPair_d M y A p ∧ KPair_d M p t C ∧
      M.mem A N ∧ M.mem t N ∧ M.mem C N ∧ Row_link_d pairs α B R D' V' := by
  have sys := it.1
  have hw := hull.1
  have bd := (sys.conditions.2.2 β).mpr ⟨D', hd'⟩
  have ad := (sys.conditions.2.2 α).mpr ⟨B, hb⟩
  have valid : ∃ y, Presentation (Definable.nameSchema θ) ρ F G b β y := by
    obtain_dep ⟨A, T, t, step, _, raw⟩ := decode_row Z hw spec it succ hb hr hd' hv'
    obtain_dep ⟨L, C, S, pool, two, repr⟩ := step
    obtain_dep ⟨p, pc⟩ := (pairs).total t C
    obtain_dep ⟨y, yp⟩ := (pairs).total A p
    exact ⟨y, α, B, R, D', V', A, T, t, L, C, S, p, succ, hb, hr, hd', hv', raw,
      pool, two, repr, yp, pc⟩
  obtain_dep ⟨y, by', a, B', R', D'', V'', A, T, t, L, C, S, p, succ', hb', hr', hd'', hv'',
    raw, pool, two, repr, yp, pc⟩ := pick β bd valid
  have eq := Structure.SuccessorOf.predecessor_eq Z.1 (sys.conditions.1.mem ad) succ succ'
  subst a
  have bq := sys.conditions.2.1.2 α B' B hb' hb
  have rq := sys.relations.2.1.2 α R' R hr' hr
  have dq := sys.conditions.2.1.2 β D'' D' hd'' hd'
  have vq := sys.relations.2.1.2 β V'' V' hv'' hv'
  subst B' R' D'' V''
  obtain ⟨hn, pn⟩ := hull_coords Z hull (hull_lookup Z hull fn nf bn by') yp
  obtain ⟨tn, cn⟩ := hull_coords Z hull pn pc
  have link := sys.links α β B R D' V' hb hr hd' hv'
    ((sys.conditions.1.mem bd).transitive.memberSubset succ.predecessor_mem)
  exact ⟨A,T,t,L,C,S,y,p,raw,pool,two,repr,by',yp,pc,hn,tn,cn,link⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
