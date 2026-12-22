import Formalizations.UniversalNull.PushMarks

/-! The old tag at zero still names the greatest element and the extended marks satisfy the lower-algebra requirement. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples
variable (src : Placed_d pairs c u Λ i d X θ r E v h W)
    (ok : Printable_d pairs w a k θ E v h)
    (num : TaggedTop_d pairs E v K L o f)
    (hom : BooleanZF.Cbh_d pairs K L o A T z F)
    (inj : ∀ x y p, ent x p F → ent y p F → x = y)
    (ins : ∀ x, M.mem x Y ↔ M.mem x X ∨ x = β)
variable (dst : TaggedTop_d pairs E₁ v₁ A T z g)
    (rk : Or_subset_rank_d pairs U η s)
    (newpos : ent β θ s)
    (matchold : ∀ α n, ent α n s → M.mem n θ → ent α n r)
    (sent : PushedTags_d M r h f F N) (high : HighExtension_d M Y N U G)
    (read : ∀ α x, TagValue_d M s l g α x ↔ ent α x G)
    (fits : FitsMarks_d M u θ E v h I Q)

variable (base : BooleanZF.Cba_d pairs K L o) (alg : BooleanZF.Cba_d pairs A T z)
    (empty : ∀ x, ¬ M.mem x u)
    (keep : KeepsTags_d M r h f s l g F)
    (rows : PushedMarks_d M I Q θ f F g J O)

include base alg hom in
theoremₛ lift_greatest (xy : ent x y F) (top : ∀ t, M.mem t K → ent t x L) :
    ∀ p, M.mem p A → ent p y T := by
  intro p hp
  obtain_dep ⟨t,adj⟩ := BooleanZF.Cbh_d.adjoint_value_l pairs zf hom base alg.toBoolean_d hp
  exact (adj.2.2 _ _ xy).mpr (top _ adj.2.1)

include src num hom dst rk fits base alg empty keep in
theoremₛ highest_tag_after_embedding :
    ∃ p, M.mem p E₁ ∧ ent p u l ∧ ∀ q, M.mem q E₁ → ent q p v₁ := by
  obtain_dep ⟨t,ht,tu,top⟩ := fits.2.1
  obtain_dep ⟨x,hx,tx⟩ := num.1.1.2.2 _ ht
  obtain_dep ⟨y,_,xy⟩ := hom.function.2.2 _ hx
  have ru := least_rank Z empty src.2.2.1 src.2.2.2.2
  obtain_dep ⟨p,n,py,pn,un⟩ := keep _ _ _ ⟨t,u,tx,tu,ru⟩ xy
  have hp := dst.1.1.input_mem_of_pairMember py
  have uu := least_rank Z empty (rk.2.1.1.1.input_mem_of_pairMember un) rk
  refine ⟨p,hp,rk.2.1.1.1.1.2 _ _ _ un uu ▸ pn,?_⟩
  intro q hq
  obtain_dep ⟨b,hb,qb⟩ := dst.1.1.2.2 _ hq
  apply (dst.2.2.2 _ _ _ _ qb py).mpr
  refine lift_greatest Z hom base alg xy ?_ b hb
  intro a ha
  by_cases eq : a = o
  · exact eq.symm ▸ base.bot_le _ hx
  obtain_dep ⟨m,ma⟩ := num.2.2.1 _ ha eq
  exact (num.2.2.2 _ _ _ _ ma tx).mp (top _ (num.1.1.input_mem_of_pairMember ma))

include src ins num hom dst rk newpos matchold sent high read fits base alg empty rows in
theoremₛ pushed_fit : FitsMarks_d M u η E₁ v₁ l J O := by
  have th := rk.2.1.1.1.output_mem_of_pairMember newpos
  have keep := high_tags Z src ins sent high read
  refine ⟨?_,highest_tag_after_embedding Z src num hom dst rk fits base alg empty keep,
    fun j hj _ hn _ hp pn =>
      earlier_rows Z src num ins dst rk newpos matchold sent high read fits rows j hj hn hp pn⟩
  intro j hj
  exact ((rows.1 _).mp hj).elim (fun h => rk.1.transitive _ th _ (fits.1 _ h))
    (fun e => e.symm ▸ th)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
