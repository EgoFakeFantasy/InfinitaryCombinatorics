import Formalizations.UniversalNull.CheapCell

/-! An internal digit equal to zero provides one open cover for the entire regular open event. -/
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
open RandomInput Samples Samples.Mesh Samples.Disintegration Birth
variable (random : Full_d pairs w P D V)
    (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (data : CellPrice_d pairs w P D B S z g)

include hw random reg alg data in
theoremₛ zero_cover (mx : Meas_d pairs w P X) (xa : Represents_d pairs w P D X a)
    (ar : ent a r g) (j : Mesh Z hw) (pt : pow T (j+1).val) (ft : fin T)
    (zero : digit (data.1.2.1 _ _ ar).1 (testScale Z hw ft) = 0) :
    ∃ O, Error_d pairs w P j.val O ∧ M.MemberSubset X O := by
  let m := testScale Z hw ft
  have power := random.2.1.1
  obtain_dep ⟨k,hk,ks,ms⟩ := join_nat Z hw (j+1).mem (m+1+1+1+1).mem
  obtain_dep ⟨U,C,eu,cl,out⟩ := mx.2 _ hk
  have mc := meas_open Z hw power (open_of_clopen cl)
  obtain_dep ⟨b,op,cb⟩ := event_of_meas Z hw random mc
  obtain_dep ⟨_,_,fg⟩ := data.1.1
  obtain_dep ⟨s,_,bs⟩ := fg.2.2 _ ((reg.1 _).mpr op)
  have close := (event_accuracy Z hw random reg alg data mx mc xa cb ar bs m
    (error_weaken Z eu ms) out).2
  change digit (data.1.2.1 _ _ ar).1 m = 0 at zero
  rw [zero,zero_add] at close
  have tiny := cheap_cell Z hw (fair_of_cell Z hw random reg alg data) cl cb bs pt ft close
  obtain_dep ⟨O,err,un⟩ := error_add Z hw power (j+1).mem (Mesh.succ j).predecessor_mem
    (error_weaken Z eu ks) ⟨open_of_clopen cl,light Z P tiny⟩
  exact ⟨O,err,fun x hx => (un x).mpr (or_iff_not_imp_left.mpr fun xu => (out x xu).mp hx)⟩

include hw random reg alg data in
theoremₛ zero_section (ha : M.mem a B) (ar : ent a r g)
    (j : Mesh Z hw) (pt : pow T (j+1).val) (ft : fin T)
    (zero : digit (data.1.2.1 _ _ ar).1 (testScale Z hw ft) = 0) :
    ∃ O, Error_d pairs w P j.val O ∧ ∀ s, M.mem s a → Almost_d pairs w P s O := by
  obtain_dep ⟨X,mx,xa⟩ := open_represents Z hw random ((reg.1 _).mp ha)
  obtain_dep ⟨O,err,xo⟩ := zero_cover Z hw random reg alg data mx.1 xa ar j pt ft zero
  exact ⟨O,err,fun s hs => almost_trans Z hw random.2.1.1 ((xa s).mp hs).2
    (almost_incl Z hw P xo)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
