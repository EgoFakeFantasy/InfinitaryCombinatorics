import Formalizations.UniversalNull.SliceLow

/-! A finite exhaustion test for disintegrating a ground state.
Only the marginal on the base is tested for continuity. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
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
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Exhaust_d / exhaust_m (w B S z L H F) in M using K₀ :=
  ⟪∀ W ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(W,z) →
    ∀ E, E ⊆ B → (∀ X ∈ E, entry_sat_l(X,W,S)) →
    (∀ P ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(P,z) → entry_sat_l(P,W,S) →
      ∃ X ∈ E, ¬ Formula.satisfies_extensionalEq_iff_eq(X,z) ∧ entry_sat_l(X,P,S)) →
    (∀ X ∈ E, ∀ Y ∈ E, BooleanZF.meet_sat_d(B,S,X,Y,z) →
      ∀ T, BooleanZF.join_sat_d(B,S,X,Y,T) → T ∈ E) →
    ∀ n ∈ w, ∃ X ∈ E, ∃ Y ∈ B, BooleanZF.meet_sat_d(B,S,X,Y,z) ∧
      BooleanZF.join_sat_d(B,S,X,Y,W) ∧
      ∀ y, entry_sat_l(Y,y,L) → ¬ frequent_sat_l(H,F,n,y)⟫

set_predicate Stable_d / stable_m (B S z L H F n c X) in M using K₀ :=
  ⟪∀ Y ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(Y,z) → entry_sat_l(Y,X,S) →
    ∀ y, entry_sat_l(Y,y,L) → often_sat_l(H,F,n,c,y)⟫
end

variable (hw : M.IsOmega w) (src : BooleanZF.Cba_d pairs B S z)
    (dst : BooleanZF.Cba_d pairs A R o) (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H) (positive : Samples.Positive_d pairs w A o H F)

include src dst emb pan tr ultra in
theoremₛ keep_mass (k : Mesh Z hw) (hc : M.mem c A)
    (xx : ent X x L) (yy : ent Y y L) (aa : ent W a L)
    (dis : BooleanZF.Meet_d pairs B S X Y z) (add : BooleanZF.Join_d pairs B S X Y W)
    (meet : BooleanZF.Meet_d pairs A R c a d)
    (heavy : Frequent_d pairs H F k.val d) (small : ¬ Frequent_d pairs H F (k+k).val y) :
    Often_d pairs H F (k+k).val c x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨M₀,mh,high⟩ := heavy
  obtain ⟨U,uh,bad⟩ := against Z ultra no
  obtain ⟨V,vh,poor⟩ := infrequent Z small ultra
  obtain ⟨K,kh,ku,kv⟩ := ultra.1.2.2.2 _ _ uh vh
  obtain ⟨D,di,dk,dm⟩ := common_trial ultra kh mh
  obtain ⟨dj,fd,_⟩ := tr.1 _ di
  obtain ⟨P,sx⟩ := slice_exists Z F x D
  obtain ⟨Q,sy⟩ := slice_exists Z F y D
  obtain ⟨T,sa⟩ := slice_exists Z F a D
  obtain ⟨E,sd⟩ := slice_exists Z F d D
  obtain ⟨sep,un⟩ := split_slices Z src dst emb pan xx yy aa dis add dj sx sy sa
  have sc := meet_slice Z pan hc (emb.function.output_mem_of_pairMember aa) meet dj sa sd
  have fp := slice_fin Z fd sx
  have fq := slice_fin Z fd sy
  have ft := slice_fin Z fd sa
  have l := lt_of_not_ge (mt (ratio_iff Z (x := c) (k+k) fd sx).mpr (bad _ (ku _ dk)))
  have r := lt_of_not_ge (mt (rate_iff Z (F := F) (x := y) (k+k) fd).mpr (poor _ (kv _ dk)))
  have h := (rate_iff Z k fd).mp (high _ dm)
  have e : votes Z hw F d fd = votes Z hw F c ft := by
    rw [votes_eq Z hw fd sd,votes_eq Z hw ft sc]
  have l' := lt_of_lt_of_le l ((size_le fp fd).mpr (inc Z (slice_sub sx)))
  have r' : (k+k)*votes Z hw F c fq < size Z hw fd := by
    rw [votes_eq Z hw fd sy] at r
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (votes_le Z hw fq F c) (Mesh.nonneg _)) r
  have upper := add_lt_add l' r'
  rw [← mul_add,← votes_add Z hw F c fp fq ft sep un,← e,add_mul] at upper
  exact upper.not_ge (add_le_add h h)

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
