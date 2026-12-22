import Formalizations.UniversalNull.MixedSequence
import YesMetaZFC.Model.Forcing.Maximum.Bounded
import QuotientBits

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
variable (ord : Cond_order_d M B R B) (hb : M.mem b B)
local_alias "Ext" => extension_l M zf B R B
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))

include ord hb in
theoremₛ sequence_name (nx : Name_d M B X) (c k w : M.Domain) :
    ∃ t, Name_d M B t ∧ ∀ Ω, ∀ gen : Generic_d M B R B Ω,
      ∀ ι : M.Domain → (Ext Ω).Domain, (∀ x r, Check_d M b x r → Qval_d M B R B Ω r (ι x)) →
      ∀ Y, Qval_d M B R B Ω X Y → ∀ P,
      (Ext Ω).IsPowerSetOf P (ι w) → (Ext Ω).IsCardinalSuccessor (ip (preserves_zfc_l ord Z gen)) (ι c) (ι k) →
      (Ext Ω).CardinalLessOrEqual (ip (preserves_zfc_l ord Z gen)) (ι c) P →
      ∀ U, Qval_d M B R B Ω t U →
        MixedSequence_d (ip (preserves_zfc_l ord Z gen)) U Y (ι c) (ι k) (ι w) := by
  obtain_dep ⟨r,cr,nr,_⟩ := zf_check_l M zf hb c
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb k
  obtain_dep ⟨u,cu,nu,_⟩ := zf_check_l M zf hb w
  let ρ : Env M 4 := ⟨Surface.sp_cons X (Surface.sp_cons r (Surface.sp_cons s (Surface.sp_cons u (Fin.elim0)))),fun _ => B⟩
  have names : ∀ i, Name_d M B (ρ.bound i) := Fin.cases nx (Fin.cases nr (Fin.cases ns (Fin.cases nu (fun i => i.elim0))))
  obtain_dep ⟨t,nt,_,pick⟩ := maximum_l ord Z sequenceBits ρ names
  refine ⟨t,nt,?_⟩
  intro Ω gen ι chk Y vy P power sc size U vu
  have ez := preserves_zfc_l ord Z gen
  let η : Env (Ext Ω) 4 := ⟨Surface.sp_cons Y (Surface.sp_cons (ι c) (Surface.sp_cons (ι k) (Surface.sp_cons (ι w) (Fin.elim0)))),fun _ => P⟩
  have vals : ∀ i, Qval_d M B R B Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vy (Fin.cases (chk _ _ cr) (Fin.cases (chk _ _ cs) (Fin.cases (chk _ _ cu) (fun i => i.elim0))))
  have erase : sequenceBits.code.erase = mixedSequence_m :=
    Definitional.ClosedFormula.erase_of_open mixedSequence_m mixedSequence_m_freeClosed
  have ex : Formula.satisfies η (.existsE sequenceBits.code.erase) := by
    obtain_dep ⟨L,law⟩ := select_reals ez power sc size Y
    rw [erase]
    exact (Formula.satisfies_exists_iff _ _).mpr ⟨L,(mixedSequence_sat_l (ip ez) ez.1 (η.push L)).mpr law⟩
  obtain_dep ⟨p,gp,hp⟩ := (forcing_closed_truth_l zf ord gen (.existsE sequenceBits.code.erase)
    sequenceBits.code.closed ρ η vals).mpr ex
  have val : ∀ i, Qval_d M B R B Ω ((ρ.push t).bound i) ((η.push U).bound i) := Fin.cases vu vals
  have ok := (forcing_closed_truth_l zf ord gen sequenceBits.code.erase sequenceBits.code.closed
    (ρ.push t) (η.push U) val).mp ⟨p,gp,(pick p (gen.proper _ gp).1 (gen.proper _ gp).2).mp hp⟩
  rw [erase] at ok
  exact (mixedSequence_sat_l (ip ez) ez.1 (η.push U)).mp ok

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
