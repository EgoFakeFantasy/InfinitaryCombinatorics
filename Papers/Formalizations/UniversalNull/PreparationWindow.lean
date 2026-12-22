import Formalizations.UniversalNull.PreparationCardinals
import Formalizations.UniversalNull.PreparationEscape
import Formalizations.UniversalNull.PreparationReals
import Formalizations.UniversalNull.Endgame
import Formalizations.UniversalNull.ForcedEscape

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
variable {M : Structure.{1}} (Z : M.Models ZFC)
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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values

/-- Once small dominating families are excluded the upper bound on
the continuum is exact. Use the existing internal Cichon inequalities. -/
theoremₛ continuum_exact (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (sc : M.IsCardinalSuccessor pairs c k) (upper : card P c)
    (dom : BelowDom_d pairs w k) : M.IsCardinalOf pairs c P := by
  obtain_dep ⟨u,hu⟩ := ZFC.cardinal_rep_l pairs Z P
  obtain_dep ⟨f,hf⟩ := hu.2
  rcases hu.1.eq_or_mem_of_cardinalLessOrEqual zf pairs sc.1
      (CantorMass.trans Z ⟨f,hf.1⟩ upper) with eq | lt
  · exact eq ▸ hu
  obtainₛ N,space := ⟪w ⟶ w⟫ using pairs
  obtain_dep ⟨b,d,_,bn,dn,_⟩ := Characteristics.bd_existence Z hw space
  have dd := Iteration.dom_at Z hw dn
  obtain_dep ⟨_,_,_,l,_,_,_,dl,lu⟩ :=
    Iteration.null_spectrum Z hw power hu (Iteration.bound_at Z hw bn) dd
  have lu' : M.mem l c := lu.elim (fun e => e.symm ▸ lt)
    (fun h => sc.1.1.transitive u lt l h)
  have dc : M.mem d c := dl.elim (fun e => e.symm ▸ lu')
    (fun h => sc.1.1.transitive l lu' d h)
  obtain_dep ⟨A,size,sub,hit⟩ := dd.2.1
  obtain_dep ⟨g,hg,no⟩ := dom A
    (CantorMass.trans Z size (ZF.cardinal_succ_bound_l pairs zf sc dc)) sub
  obtain_dep ⟨q,hq,bound⟩ := hit g hg
  exact (no q hq bound).elim

include prep gen gb chk full inj in
theoremₛ combined_window (sa : Ground.Level_d pairs w a)
    (sk : Ground.Level_d pairs a k) (sc : Ground.Level_d pairs k c)
    (cc : Ccc_d M pairs k B R B) (size : ∀ e, M.mem e D → card e a) (large : card B c)
    {P : (target).Domain} (power : (target).IsPowerSetOf P (ι w))
    (dom : BelowDom_d (pairing ez) (ι w) (ι k)) :
    Window_d (pairing ez) (ι w) P (ι a) (ι k) (ι c) := by
  obtain ⟨α,β,γ⟩ := keep_three_successors Z prep gen gb ι chk full inj sa.1 sk.1 sc.1 cc
  have nat := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) prep.omega
  have ak := inc Z (sk.1.1.1.transitive.memberSubset sk.1.2.1)
  have kc := inc Z (sc.1.1.1.transitive.memberSubset sc.1.2.1)
  have inf : M.IsInfiniteCardinal pairs w c :=
    ⟨sc.1.1,CantorMass.trans Z prep.inf.2 (CantorMass.trans Z ak kc)⟩
  have up := continuum_upper Z prep gen gb ι chk full inj size large ak inf sc power
  exact ⟨nat,power,α,β,γ,continuum_exact ez nat power γ up dom⟩

include prep gen gb chk full inj in
theoremₛ combined_endgame (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (sa : Ground.Level_d pairs w a) (sk : Ground.Level_d pairs a k) (sc : Ground.Level_d pairs k c)
    (cc : Ccc_d M pairs k B R B) (size : ∀ e, M.mem e D → card e a) (large : card B c)
    (prices : Priced_d pairs w D R)
    {P : (target).Domain} (power : (target).IsPowerSetOf P (ι w))
    (trace : Trace_d (pairing ez) (ι w) P (ι a) (ι k))
    (sample : SampleHits_d (pairing ez) (ι w) P (ι k))
    (dom : BelowDom_d (pairing ez) (ι w) (ι k)) : Endgame_d (pairing ez) := by
  have win := combined_window Z prep gen gb ι chk full inj sa sk sc cc size large power dom
  obtainₛ A,space := ⟪w ⟶ w⟫ using pairs
  obtain_dep ⟨f,hf⟩ := Samples.baire_size Z sa space
  exact ⟨ι w,P,ι a,ι k,ι c,ι A,win,trace,sample,dom,⟨ι f,image_injection_l ι inj full hf⟩,
    combined_escape Z prep gen gb ι chk full inj enum onto prices space⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
