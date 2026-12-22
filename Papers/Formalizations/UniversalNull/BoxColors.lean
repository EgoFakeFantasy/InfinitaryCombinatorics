import Formalizations.UniversalNull.RowTransport

/-! Projections of a nonempty box are exactly the constituent cells.
This converts rectangle tags into pointwise bounds on a row of labels. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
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
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)
variable {σ : M.Domain}

def ColorRow (I₀ : kpair_convention_l.Interpretation M) (w P Q p σ : M.Domain) : Prop :=
  ∀ c A t, ent c A Q → ent c t σ → Color_d I₀ w P A p t

def TaggedRow (I₀ : kpair_convention_l.Interpretation M) (w P Q L p σ : M.Domain) : Prop :=
  ∀ c A t, ent c A Q → ent c t σ → Tagged_d I₀ w P L p A t

include hw py in
theoremₛ color_row (sys : System_d pairs w P X K L a B R) (hp : M.mem p B)
    (row : CellRow_d pairs w P E Q) (pins : Pins_d pairs w P K Q E p) :
    ∃ σ, fn σ E K ∧ ColorRow pairs w P Q p σ := by
  obtain_dep ⟨_,_,ff⟩ := row.1
  obtainₛ σ,fn,read := ⟪c ∈ E ↦ t ∈ K | t ∈ K ∧ ∀ A, entry_sat_l(c,A,Q) →
    color_sat_l(w,P,A,p,t)⟫ using pairs
  case total =>
    intro c hc
    obtain_dep ⟨A,_,ca⟩ := ff.2.2 c hc
    obtain_dep ⟨t,ht,ct⟩ := pins c hc A ca
    exact ⟨t,ht,fun B cb => (ff.1.2 c A B ca cb) ▸ ct⟩
  case unique =>
    rintro c hc t u ⟨_,ct⟩ ⟨_,du⟩
    obtain_dep ⟨A,_,ca⟩ := ff.2.2 c hc
    obtain_dep ⟨k,hk,n,_,a,ha,cell⟩ := row.2.1 c A ca
    exact Forest.unique Z ((sys.2.1 p).mp hp).1
      (((color_iff Z hw py hk cell).mp (ct A ca)) a ha (agree_self n a))
      (((color_iff Z hw py hk cell).mp (du A ca)) a ha (agree_self n a))
  exact ⟨σ,fn,fun c A t ca ct => ((read c t).mp ct).2.2 A ca⟩

include hw py index in
theoremₛ project_box (row : CellRow_d pairs w P E Q)
    (box : TrackBox_d M w P J Q U) (hu : M.mem u U) (ca : ent c A Q) (hx : M.mem x A) :
    ∃ v, M.mem v U ∧ Tape_d M w J c w v x := by
  obtain_dep ⟨_,_,ff⟩ := row.1
  have hc := ff.input_mem_of_pairMember ca
  obtain_dep ⟨_,_,_,_,_,_,tube⟩ := row.2.1 c A ca
  have xp := ((tube x).mp hx).1
  obtainₛ g,gg,read := ⟪j ∈ E ↦ y ∈ P | y ∈ P ∧ ((j = c ∧ y = x) ∨
    (j ≠ c ∧ tape_sat_l(w,J,j,w,u,y)))⟫ using pairs
  case total =>
    intro j _
    by_cases h : j = c
    · exact ⟨x,xp,.inl ⟨h,rfl⟩⟩
    obtain_dep ⟨y,hy,ty⟩ := read_track Z py index j u
    exact ⟨y,hy,.inr ⟨h,ty⟩⟩
  case unique =>
    rintro j hj y z ⟨hy,h⟩ ⟨hz,k⟩
    rcases h with ⟨h,rfl⟩|⟨h,ty⟩ <;> rcases k with ⟨k,rfl⟩|⟨k,tz⟩
    · rfl
    · exact (k h).elim
    · exact (h k).elim
    exact track_eq Z hw py index hj hy hz ty tz
  obtain_dep ⟨v,hv,packed⟩ := pack Z py index gg
  refine ⟨v,(box v).mpr ⟨hv,?_⟩,packed c hc x ((read c x).mpr ⟨hc,xp,.inl ⟨rfl,rfl⟩⟩)⟩
  intro j B jb
  have hj := ff.input_mem_of_pairMember jb
  obtain_dep ⟨y,hy,jy⟩ := gg.2.2 j hj
  refine (track_in Z hw py index hj hy (packed j hj y jy)).mpr ?_
  rcases ((read j y).mp jy).2.2 with ⟨rfl,rfl⟩|⟨_,ty⟩
  · exact (ff.1.2 _ A B ca jb) ▸ hx
  exact ((box u).mp hu).2 j B jb y hy ty

include hw py index in
theoremₛ tagged_row (row : CellRow_d pairs w P E Q)
    (box : TrackBox_d M w P J Q U) (hu : M.mem u U) (sub : M.MemberSubset U Y)
    (tags : TupleTags_d pairs w P E J L p Y σ) : TaggedRow pairs w P Q L p σ := by
  intro c A t ca ct
  obtain_dep ⟨_,_,ff⟩ := row.1
  obtain_dep ⟨V,_,tag,all⟩ := tags c (ff.input_mem_of_pairMember ca) t ct
  intro x hx
  obtain_dep ⟨v,hv,tx⟩ := project_box Z hw py index row box hu ca hx
  obtain_dep ⟨_,_,_,_,_,_,tube⟩ := row.2.1 c A ca
  exact tag x (all v (sub v hv) x ((tube x).mp hx).1 tx)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
