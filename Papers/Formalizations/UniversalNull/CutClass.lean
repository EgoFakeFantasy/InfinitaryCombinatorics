import Formalizations.UniversalNull.IncreasingClass
import Formalizations.UniversalNull.LexIntervals

/-! The cut chain is closed under intersection. Two applications of the Dynkin argument pass this to its generated class. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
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
variable (hw : M.IsOmega w) (py : pow P w)

variable (dy : Dynkin_d pairs w P D) (hu : Hull_d pairs w P C D)
    (cc : Cuts_d M w P C)

include dy in
theoremₛ cap_test (ha : M.mem A D) :
    ∃ E, Dynkin_d pairs w P E ∧ ∀ X, M.mem X E ↔ M.mem X D ∧
      ∀ Y, Cap_d M A X Y → M.mem Y D := by
  obtainₛ E,read := ⟪X ∈ D | ∀ Y, Laws.cap_sat_l(A,X,Y) → Y ∈ D⟫
  refine ⟨E,⟨(read _).mpr ⟨dy.1,?_⟩,fun X hx => dy.2.1 X ((read X).mp hx).1,?_,?_⟩,read⟩
  · intro Y cap
    have eq := Z.1.eq_of_same_members Y A fun x => (cap x).trans
      ⟨And.left,fun h => ⟨h,dy.2.1 _ ha x h⟩⟩
    exact eq.symm ▸ ha
  · intro X hx Y hy yx U diff
    obtain ⟨xd,cx⟩ := (read X).mp hx
    obtain ⟨yd,cy⟩ := (read Y).mp hy
    refine (read U).mpr ⟨dy.2.2.1 _ xd _ yd yx U diff,?_⟩
    intro V cap
    obtainₛ B,b := ⟪x ∈ A | x ∈ X⟫
    obtainₛ T,t := ⟪x ∈ A | x ∈ Y⟫
    apply dy.2.2.1 _ (cx _ b) _ (cy _ t) _ V
    · intro x
      rw [cap x,diff x,b x,t x]
      exact ⟨fun q => ⟨⟨q.1,q.2.1⟩,fun e => q.2.2 e.2⟩,
        fun q => ⟨q.1.1,q.1.2,fun e => q.2 ⟨q.1.1,e⟩⟩⟩
    intro x a
    exact (b x).mpr ⟨((t x).mp a).1,yx x ((t x).mp a).2⟩
  intro F sub count rise U un
  refine (read _).mpr ⟨dy.2.2.2 _ (fun X hx => ((read X).mp (sub X hx)).1) count rise U un,?_⟩
  intro V cap
  obtain ⟨R,small,back,forth⟩ := cap_family Z A count
  refine dy.2.2.2 R ?_ small (map_rising rise back forth) V ?_
  · intro Y hy
    obtain ⟨X,hx,cut⟩ := back Y hy
    exact ((read _).mp (sub X hx)).2 _ cut
  intro x
  rw [cap x,un x]
  constructor
  · rintro ⟨xa,X,hx,xx⟩
    obtain ⟨Y,hy,b⟩ := forth _ hx
    exact ⟨Y,hy,(b x).mpr ⟨xa,xx⟩⟩
  rintro ⟨Y,hy,xy⟩
  obtain ⟨X,hx,b⟩ := back _ hy
  exact ⟨((b x).mp xy).1,X,hx,((b x).mp xy).2⟩

include hu cc in
theoremₛ from_cut (ac : M.mem A C) : M.mem A D :=
  (hu _).mpr ⟨((cc _).mp ac).1.1,fun _ _ sub => sub _ ac⟩

include hu in
theoremₛ cap_step (ad : M.mem A D)
    (ok : ∀ B, M.mem B C → M.mem B D ∧ ∀ X, Cap_d M A B X → M.mem X D)
    (bd : M.mem B D) (cap : Cap_d M A B X) : M.mem X D := by
  obtain ⟨E,e,read⟩ := cap_test Z (hull_closed Z hu) ad
  exact ((read _).mp (((hu _).mp bd).2 E e (fun Y hy => (read Y).mpr (ok Y hy)))).2 _ cap

include hu cc hw in
theoremₛ hull_cap (ad : M.mem A D) (bd : M.mem B D) (cap : Cap_d M A B X) :
    M.mem X D := by
  refine cap_step Z hu ad ?_ bd cap
  intro Y yc
  have yd := from_cut Z hu cc yc
  refine ⟨yd,fun U r => cap_step Z hu yd ?_ ad (fun x => (r x).trans and_comm)⟩
  intro T tc
  have td := from_cut Z hu cc tc
  refine ⟨td,?_⟩
  intro V q
  rcases chain Z hw ((cc _).mp yc) ((cc _).mp tc) with sub|sub
  · have eq := Z.1.eq_of_same_members V Y fun x => (q x).trans
      ⟨And.left,fun hu => ⟨hu,sub x hu⟩⟩
    exact eq.symm ▸ yd
  have eq := Z.1.eq_of_same_members V T fun x => (q x).trans
    ⟨And.right,fun hu => ⟨sub x hu,hu⟩⟩
  exact eq.symm ▸ td

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
