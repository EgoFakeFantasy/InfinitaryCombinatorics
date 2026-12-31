import Formalizations.UniversalNull.DiagonalOldClopen

/-! Agreement of the two ground maps on the internal naturals suffices
for a sample read through the inserted stage. No external well-foundedness
of the models or of their naturals is needed. -/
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
open RandomInput
variable {N₀ N₁ : Structure.{u}} (Z₀ : N₀.Models ZFC) (Z₁ : N₁.Models ZFC)
    (j : M.Domain → N₀.Domain) (m : N₀.Domain → N₁.Domain) (l : M.Domain → N₁.Domain)
    (fullJ : ∀ x y, N₀.mem y (j x) ↔ ∃ a, M.mem a x ∧ j a = y)
    (fullM : ∀ x y, N₁.mem y (m x) ↔ ∃ a, N₀.mem a x ∧ m a = y)
    (fullL : ∀ x y, N₁.mem y (l x) ↔ ∃ a, M.mem a x ∧ l a = y)
    (oneM : Function.Injective m)
    (agree : ∀ n, M.mem n w → m (j n) = l n)
variable {x' y' Q' : N₀.Domain} {Q'' F' : N₁.Domain}

include Z₁ fullJ fullM fullL agree
theoremₛ same_subset (sub : M.MemberSubset x w) : m (j x) = l x := by
  apply Z₁.1.eq_of_same_members
  intro v
  rw [fullM,fullL]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain_dep ⟨a,ha,rfl⟩ := (fullJ _ _).mp hy
    exact ⟨a,ha,(agree _ (sub _ ha)).symm⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨j a,(fullJ _ _).mpr ⟨a,ha,rfl⟩,agree _ (sub _ ha)⟩

include Z₀ oneM py in
theoremₛ chart_triangle (oneJ : Function.Injective j) (ff : fn f P P)
    (powQ : N₀.IsPowerSetOf Q' (j w)) (hx : N₀.mem x' Q') (hy : N₀.mem y' Q')
    (pt : GraphClosure_d N₀ (j w) (j f) x' y')
    (powF : N₁.IsPowerSetOf Q'' (l w))
    (ext : Extends_d N₁ (l w) Q'' (l f) F') :
    Entry_d N₁ (m x') (m y') F' := by
  have same := same_subset Z₁ j m l fullJ fullM fullL agree (x := w) (fun _ h => h)
  have on {v} (hv : N₀.mem v Q') : N₁.mem (m v) Q'' := by
    apply (powF _).mpr
    rw [←same]
    exact (subset_iff m oneM fullM).mpr ((powQ _).mp hv)
  refine (ext _ _).mpr ⟨on hx,on hy,?_⟩
  rw [←same]
  intro a ha b hb
  obtain_dep ⟨r,hr,rfl⟩ := (fullM _ _).mp ha
  obtain_dep ⟨s,hs,rfl⟩ := (fullM _ _).mp hb
  obtain_dep ⟨u,v,uv,xu,yv⟩ := pt _ hr _ hs
  obtain_dep ⟨p,q,pq,rfl,rfl⟩ := image_entry_pull_l kp Z₀.1 j oneJ fullJ uv
  have up := same_subset Z₁ j m l fullJ fullM fullL agree
    ((py p).mp (ff.input_mem_of_pairMember pq))
  have vq := same_subset Z₁ j m l fullJ fullM fullL agree
    ((py q).mp (ff.output_mem_of_pairMember pq))
  have one := (old_agree m oneM fullM).mpr xu
  have two := (old_agree m oneM fullM).mpr yv
  rw [up] at one
  rw [vq] at two
  exact ⟨l p,l q,by
    obtain_dep ⟨z,pz,zf'⟩ := pq
    exact ⟨l z,image_kpair_l l fullL pz,(fullL _ _).mpr ⟨z,zf',rfl⟩⟩,one,two⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
