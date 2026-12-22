import Formalizations.UniversalNull.RowEstimate

/-! The same trial works simultaneously for every row, even when the finite index set is nonstandard. -/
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
variable {w P X T R b D V k l m n i j q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {hw : M.IsOmega w} {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
open YesMetaZFC.SetTheory.Internal
variable (p : Profiles_d pairs w I J G) (n : Mesh Z hw)
    (ei : M.MemberSubset E I) (dj : M.MemberSubset D J) (fe : fin E) (fd : fin D)
variable (pf : Profile_d pairs w I f)
    (tr : Trials_d pairs w J L H)
    (ultra : FilterZF.Maximal_d (ℳ := M) L H)

include tr ultra pf p fe ei in
theoremₛ uniform_rows (means : RowMeans_d pairs w I H f G) :
    ∃ W, M.mem W H ∧ ∀ D, M.mem D W → ∀ i, M.mem i E → RowEstimate_d pairs D i f G n.val := by
  let ρ := (((((Definable.nilEnv w).push I).push H).push f).push G).push n.val
  let φ : UnarySchema 5 := {code := closedₛ[uniformRows_m_freeClosed] uniformRows_m}
  have read X : φ.denote ρ X ↔ UniformRows_d pairs X n.val G f H I :=
    readₛ uniformRows_sat_l pairs Z.1 (ρ.push X)
  suffices h : φ.denote ρ E from (read E).mp h ei
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ E fe
  · intro X empty
    exact (read X).mpr fun _ => ⟨L,tr.2.1.2.1,fun _ _ i hi => (empty i hi).elim⟩
  intro X i Y _ ih ins
  apply (read Y).mpr
  intro yi
  have xi : M.MemberSubset X I := fun x hx => yi x ((ins x).mpr (.inl hx))
  have hi := yi i ((ins i).mpr (.inr rfl))
  obtain_dep ⟨U,uh,old⟩ := (read X).mp ih xi
  obtain_dep ⟨V,vh,new⟩ := row_estimate Z p n pf tr ultra means hi
  obtain_dep ⟨W,wh,wu,wv⟩ := tr.2.1.2.2.2 U V uh vh
  refine ⟨W,wh,?_⟩
  intro D dw j hj
  rcases (ins j).mp hj with h | rfl
  · exact old D (wu D dw) _ h
  exact new D (wv D dw)

include tr ultra pf p in
theoremₛ uniform_sum (fi : fin I) (means : RowMeans_d pairs w I H f G) :
    ∃ W, M.mem W H ∧ ∀ D, M.mem D W → ∀ (dj : M.MemberSubset D J) (fd : fin D),
      Near (total Z pf n (fun _ h => h) fi * size Z hw fd) (gridTotal Z p n (fun _ h => h) dj fi fd)
        (size Z hw fi * (size Z hw fd + size Z hw fd)) := by
  obtain_dep ⟨W,wh,test⟩ := uniform_rows Z p n (fun _ h => h) fi pf tr ultra means
  refine ⟨W,wh,?_⟩
  intro D dw dj fd
  apply grid_estimate Z p n (fun _ h => h) dj fi fd pf _ _
  intro i hi
  exact (row_estimate_iff Z p n dj fd pf hi).mp (test D dw i hi)

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
