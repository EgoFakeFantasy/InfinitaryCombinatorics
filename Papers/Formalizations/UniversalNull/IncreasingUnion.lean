import Formalizations.UniversalNull.ClassAlgebra

/-! A countable union is the increasing union of finite subunions. The indexing injection and every subunion live in the model. -/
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

variable (M : Structure.{u}) in
set_predicate FirstSets_d / firstSets_m (F f n G) in M :=
  ⟪∀ X, X ∈ G ↔ X ∈ F ∧ ∃ i ∈ n, entry_sat_l(X,i,f)⟫

include hw in
theoremₛ countable_run (cnt : card F w) (un : M.IsUnionOf U F) :
    ∃ R, card R w ∧ Rising_d M R ∧ M.IsUnionOf U R ∧ ∀ Y, M.mem Y R →
      ∃ G, M.MemberSubset G F ∧ Finite_d pairs w G ∧ M.IsUnionOf Y G := by
  obtain ⟨f,ff,inj⟩ := cnt
  obtainₛ Q,pq := ⟪𝒫(U)⟫
  obtainₛ g,fg,read := ⟪n ∈ w ↦ Y ∈ Q | ∃ G, firstSets_sat_l(F,f,n,G) ∧
    Formula.satisfies_isUnion_iff(Y,G)⟫ using pairs
  case total =>
    intro n _
    obtainₛ G,cut := ⟪X ∈ F | ∃ i ∈ n, entry_sat_l(X,i,f)⟫
    obtainₛ Y,uy := ⟪⋃G⟫
    exact ⟨Y,G,cut,uy⟩
  case unique =>
    rintro n _ Y V ⟨G,a,b⟩ ⟨H,c,d⟩
    have eq := Z.1.eq_of_same_members G H fun X => (a X).trans (c X).symm
    subst H
    exact Z.1.eq_of_same_members Y V fun x => (b x).trans (d x).symm
  case bound =>
    rintro n Y _ ⟨G,cut,uy⟩
    apply (pq _).mpr
    intro x xy
    obtain ⟨X,hx,xx⟩ := (uy x).mp xy
    exact (un _).mpr ⟨X,((cut _).mp hx).1,xx⟩
  obtainₛ R,ran := ⟪ranₛ(g)⟫
  have mono {n m Y V} (ny : ent n Y g) (mv : ent m V g) (nm : M.MemberSubset n m) :
      M.MemberSubset Y V := by
    obtain ⟨_,G,a,b⟩ := (read _ _).mp ny
    obtain ⟨_,H,c,d⟩ := (read _ _).mp mv
    intro x xy
    obtain ⟨X,hx,xx⟩ := (b _).mp xy
    obtain ⟨xf,i,hi,xi⟩ := (a _).mp hx
    exact (d _).mpr ⟨X,(c _).mpr ⟨xf,i,nm _ hi,xi⟩,xx⟩
  refine ⟨R,family_size Z fg ran,⟨?_,?_⟩,?_,?_⟩
  · obtain ⟨o,_,ho⟩ := hw.1.1
    obtain ⟨Y,_,oy⟩ := fg.2.2 _ ho
    exact ⟨Y,(ran Y).mpr ⟨o,oy⟩⟩
  · intro Y yr V vr
    obtain ⟨n,ny⟩ := (ran _).mp yr
    obtain ⟨m,mv⟩ := (ran _).mp vr
    obtain ⟨k,hk,nk,mk⟩ := join_nat Z hw (fg.input_mem_of_pairMember ny) (fg.input_mem_of_pairMember mv)
    obtain ⟨W,_,kw⟩ := fg.2.2 _ hk
    exact ⟨W,(ran W).mpr ⟨k,kw⟩,mono ny kw nk,mono mv kw mk⟩
  · intro x
    constructor
    · intro xu
      obtain ⟨X,hx,xx⟩ := (un _).mp xu
      obtain ⟨i,hi,xi⟩ := ff.2.2 _ hx
      obtain ⟨n,suc,hn⟩ := hw.1.2 _ hi
      obtain ⟨Y,_,ny⟩ := fg.2.2 _ hn
      obtain ⟨_,G,a,b⟩ := (read _ _).mp ny
      exact ⟨Y,(ran _).mpr ⟨n,ny⟩,(b _).mpr ⟨X,(a _).mpr ⟨hx,i,suc.predecessor_mem,xi⟩,xx⟩⟩
    rintro ⟨Y,yr,xy⟩
    obtain ⟨n,ny⟩ := (ran _).mp yr
    exact (pq _).mp (fg.output_mem_of_pairMember ny) _ xy
  intro Y yr
  obtain ⟨n,ny⟩ := (ran _).mp yr
  obtain ⟨hn,G,cut,b⟩ := (read _ _).mp ny
  obtainₛ j,fj,jr := ⟪X ∈ G ↦ i ∈ n | entry_sat_l(X,i,f)⟫ using pairs
  case total =>
    intro X xg
    obtain ⟨_,i,_,xi⟩ := (cut _).mp xg
    exact ⟨i,xi⟩
  case unique => exact fun X _ i k => ff.1.2 X i k
  case bound =>
    intro X i xg xi
    obtain ⟨_,k,kn,xk⟩ := (cut _).mp xg
    exact ff.1.2 X k i xk xi ▸ kn
  exact ⟨G,fun X hx => ((cut _).mp hx).1,⟨n,hn,j,fj,fun X W i xi wi =>
    inj X W i ((jr _ _).mp xi).2 ((jr _ _).mp wi).2⟩,b⟩

variable (hu : Hull_d pairs w P C D) (cc : Cuts_d M w P C)
include hw hu cc
theoremₛ hull_countable (sub : M.MemberSubset F D) (cnt : card F w) (un : M.IsUnionOf U F) :
    M.mem U D := by
  obtain ⟨R,size,rise,u,read⟩ := countable_run Z hw cnt un
  refine (hull_closed Z hu).2.2.2 R ?_ size rise U u
  intro Y yr
  obtain ⟨G,gf,small,uy⟩ := read _ yr
  exact hull_finite Z hw hu cc (fun X xg => sub X (gf X xg)) small uy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
