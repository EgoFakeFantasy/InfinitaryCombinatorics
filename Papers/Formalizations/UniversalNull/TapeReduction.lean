import Formalizations.UniversalNull.KeyTapes

/-! Remove a designated key from a partition of the bit coordinates. Each remaining channel factors through the complementary injection. -/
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
open Prefix Forest Insertion
local_alias "injN" => fun f => M.IsSetInjectionFromTo pairs f w w
variable (idx : TapeIndex_d M w E J)
    (add : ∀ k, M.mem k E ↔ M.mem k K ∨ k = i)
    (fresh : ¬ M.mem i K) (hc : M.mem c K)
    (last : Channel_d pairs w J w i l)
    (split : BitSplit_d pairs w h l)

include Z in
theoremₛ restrict_tracks (J : M.Domain) (fh : fn h w w) :
    ∃ T, ∀ c n j, Bit_d M T c n w j ↔ ∃ t, Bit_d M J c n w t ∧ ent j t h := by
  obtainₛ U,un := ⟪⋃J⟫
  obtainₛ W,uw := ⟪⋃U⟫
  obtainₛ E,join := ⟪W ∪ w⟫
  obtainₛ T,_gr,read := ⟪a,j ∈ E | ∃ t, entry_sat_l(a,t,J) ∧ entry_sat_l(j,t,h)⟫ using pairs
  refine ⟨T,fun c n j => ?_⟩
  constructor
  · rintro ⟨a,tile,aj⟩
    obtain_dep ⟨_,_,t,at',jt⟩ := (read _ _).mp aj
    exact ⟨t,⟨a,tile,at'⟩,jt⟩
  rintro ⟨t,⟨a,tile,at'⟩,jt⟩
  have ha : M.mem a W := by
    obtain_dep ⟨v,⟨_,r,_,ar,vr⟩,vh⟩ := at'
    exact (uw _).mpr ⟨r,(un _).mpr ⟨v,vh,(vr _).mpr (.inr rfl)⟩,(ar _).mpr (.inl rfl)⟩
  exact ⟨a,tile,(read _ _).mpr ⟨(join _).mpr (.inl ha),
    (join _).mpr (.inr (fh.input_mem_of_pairMember jt)),t,at',jt⟩⟩

include idx add fresh hc last split in
theoremₛ reduce_tapes (one : (∀ a, M.mem a K → a = c) → Channel_d pairs w J w c h) :
    ∃ T, KeyTapes_d M w K T ∧ ∀ a, M.mem a K → ∀ f, Channel_d pairs w J w a f →
      ∃ g, Channel_d pairs w T w a g ∧ Composite_d M g h f := by
  obtain_dep ⟨T,read⟩ := restrict_tracks Z J split.1.1
  have sub a (ha : M.mem a K) := (add _).mpr (.inl ha)
  have main : TapeIndex_d M w K T := by
    refine ⟨?_,?_,?_,?_⟩
    · intro a ha n hn
      obtain_dep ⟨t,ht,nt⟩ := idx.1 _ (sub _ ha) _ hn
      rcases split.2.2.2 _ ht with ⟨j,jt⟩ | ⟨j,jt⟩
      · exact ⟨j,split.1.1.input_mem_of_pairMember jt,(read _ _ _).mpr ⟨t,nt,jt⟩⟩
      exact (fresh ((idx.2.2.1 _ _ _ _ _ nt ((last.2 _ _).mp jt).2).1 ▸ ha)).elim
    · intro a n j k nj nk
      obtain_dep ⟨t,nt,jt⟩ := (read _ _ _).mp nj
      obtain_dep ⟨u,nu,ku⟩ := (read _ _ _).mp nk
      exact split.1.2 _ _ _ jt (idx.2.1 _ _ _ _ nu nt ▸ ku)
    · intro a n b m j nj mj
      obtain_dep ⟨t,nt,jt⟩ := (read _ _ _).mp nj
      obtain_dep ⟨u,mu,ju⟩ := (read _ _ _).mp mj
      exact idx.2.2.1 _ _ _ _ _ nt (split.1.1.1.2 _ _ _ ju jt ▸ mu)
    intro j hj
    obtain_dep ⟨t,ht,jt⟩ := split.1.1.2.2 _ hj
    obtain_dep ⟨a,ha,n,hn,nt⟩ := idx.2.2.2 _ ht
    rcases (add _).mp ha with ha|rfl
    · exact ⟨a,ha,n,hn,(read _ _ _).mpr ⟨t,nt,jt⟩⟩
    exact (split.2.2.1 _ _ _ jt ((last.2 _ _).mpr ⟨hn,nt⟩)).elim
  refine ⟨T,⟨main,?_⟩,?_⟩
  · intro a ha eq n hn
    have e := eq c hc
    subst a
    obtain_dep ⟨t,_,nt⟩ := split.1.1.2.2 _ hn
    exact (read _ _ _).mpr ⟨t,(((one eq).2 _ _).mp nt).2,nt⟩
  intro a ha f ch
  obtain_dep ⟨g,cg⟩ := tape_channel Z main ha
  refine ⟨g,cg,fun n t => ?_⟩
  constructor
  · intro nt
    obtain_dep ⟨j,_,nj⟩ := cg.1.1.2.2 _ (ch.1.1.input_mem_of_pairMember nt)
    obtain_dep ⟨u,nu,ju⟩ := (read _ _ _).mp (((cg.2 _ _).mp nj).2)
    exact ⟨j,nj,idx.2.1 _ _ _ _ nu ((ch.2 _ _).mp nt).2 ▸ ju⟩
  rintro ⟨j,nj,jt⟩
  obtain ⟨hn,b⟩ := (cg.2 _ _).mp nj
  obtain_dep ⟨u,nu,ju⟩ := (read _ _ _).mp b
  exact (ch.2 _ _).mpr ⟨hn,split.1.1.1.2 _ _ _ ju jt ▸ nu⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
