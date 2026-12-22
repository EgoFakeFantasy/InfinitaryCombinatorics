import Formalizations.UniversalNull.CutPoint

/-! An internal Dynkin class uses differences of nested sets and increasing countable unions. -/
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

section
variable (M : Structure.{u})
set_predicate Minus_d / minus_m (X Y U) in M :=
  ⟪∀ x, x ∈ U ↔ x ∈ X ∧ x ∉ Y⟫
set_predicate Cap_d / cap_m (X Y U) in M :=
  ⟪∀ x, x ∈ U ↔ x ∈ X ∧ x ∈ Y⟫
set_predicate Rising_d / rising_m (F) in M :=
  ⟪(∃ X, X ∈ F) ∧ ∀ X ∈ F, ∀ Y ∈ F, ∃ Z ∈ F, X ⊆ Z ∧ Y ⊆ Z⟫
end

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Dynkin_d / dynkin_m (w P D) in M using I₀ :=
  ⟪P ∈ D ∧ (∀ X ∈ D, X ⊆ P) ∧
    (∀ X ∈ D, ∀ Y ∈ D, Y ⊆ X → ∀ U, minus_sat_l(X,Y,U) → U ∈ D) ∧
    ∀ F, F ⊆ D → Formula.satisfies_cardinalLessOrEqual_iff(F,w) → rising_sat_l(F) →
      ∀ U, Formula.satisfies_isUnion_iff(U,F) → U ∈ D⟫
set_predicate Hull_d / hull_m (w P C D) in M using I₀ :=
  ⟪∀ X, X ∈ D ↔ X ⊆ P ∧ ∀ E, Dynkin_d(w,P,E) → C ⊆ E → X ∈ E⟫
end

theoremₛ hull (w P C : M.Domain) : ∃ D, Hull_d pairs w P C D := by
  obtainₛ D,cut := ⟪X ∈ 𝒫(P) | ∀ E, dynkin_sat_l(w,P,E) → C ⊆ E → X ∈ E⟫ using pairs
  exact ⟨D,cut⟩

theoremₛ hull_closed (h : Hull_d pairs w P C D) : Dynkin_d pairs w P D := by
  refine ⟨(h _).mpr ⟨fun _ x => x,fun _ d _ => d.1⟩,fun X hx => ((h X).mp hx).1,?_,?_⟩
  · intro X hx Y hy yx U diff
    obtain ⟨xp,r⟩ := (h _).mp hx
    exact (h U).mpr ⟨fun x hu => xp x ((diff x).mp hu).1,fun E d c =>
      d.2.2.1 _ (r E d c) _ (((h _).mp hy).2 E d c) yx U diff⟩
  intro F sub count rise U un
  refine (h _).mpr ⟨?_,fun E d c => d.2.2.2 F
    (fun X hx => ((h X).mp (sub X hx)).2 E d c) count rise U un⟩
  intro x xu
  obtain ⟨X,hx,xx⟩ := (un _).mp xu
  exact ((h _).mp (sub _ hx)).1 _ xx

theoremₛ cap_family (A : M.Domain) (count : card F w) :
    ∃ R, card R w ∧ (∀ Y, M.mem Y R → ∃ X, M.mem X F ∧ Cap_d M A X Y) ∧
      ∀ X, M.mem X F → ∃ Y, M.mem Y R ∧ Cap_d M A X Y := by
  obtainₛ Q,pq := ⟪𝒫(A)⟫
  obtainₛ g,ff,read := ⟪X ∈ F ↦ Y ∈ Q | Laws.cap_sat_l(A,X,Y)⟫ using pairs
  case total =>
    intro X _
    obtainₛ Y,cut := ⟪y ∈ A | y ∈ X⟫
    exact ⟨Y,cut⟩
  case unique => exact fun _ _ _ _ e f => Z.1.eq_of_same_members _ _ fun x => (e x).trans (f x).symm
  case bound => exact fun _ Y _ e => (pq _).mpr fun x h => ((e x).mp h).1
  obtainₛ R,ran := ⟪ranₛ(g)⟫
  refine ⟨R,CantorMass.trans Z (family_size Z ff ran) count,?_,?_⟩
  · intro Y yr
    obtain ⟨X,xy⟩ := (ran _).mp yr
    exact ⟨X,(read _ _).mp xy⟩
  intro X hx
  obtain ⟨Y,_,xy⟩ := ff.2.2 _ hx
  exact ⟨Y,(ran _).mpr ⟨X,xy⟩,((read _ _).mp xy).2⟩

theoremₛ map_rising (rise : Rising_d M F)
    (back : ∀ Y, M.mem Y R → ∃ X, M.mem X F ∧ Cap_d M A X Y)
    (forth : ∀ X, M.mem X F → ∃ Y, M.mem Y R ∧ Cap_d M A X Y) :
    Rising_d M R := by
  obtain ⟨X,hx⟩ := rise.1
  obtain ⟨Y,hy,_⟩ := forth _ hx
  refine ⟨⟨Y,hy⟩,?_⟩
  intro V hv W hw'
  obtain ⟨B,hb,b⟩ := back _ hv
  obtain ⟨C,hc,c⟩ := back _ hw'
  obtain ⟨T,ht,bt,ct⟩ := rise.2 _ hb _ hc
  obtain ⟨U,hu,u⟩ := forth _ ht
  exact ⟨U,hu,fun x e => (u _).mpr ⟨((b x).mp e).1,bt x ((b x).mp e).2⟩,
    fun x e => (u _).mpr ⟨((c x).mp e).1,ct x ((c x).mp e).2⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
