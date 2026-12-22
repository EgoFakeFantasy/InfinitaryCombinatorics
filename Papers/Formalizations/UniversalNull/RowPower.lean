import Formalizations.UniversalNull.ForestSeparation
import Formalizations.UniversalNull.TapeSeparation

/-! The actual forcing power of the label order, with compatibility
calculated coordinatewise using an internal choice function. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate RowPower_d / rowPower_m (E K L D V) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionSpace_iff(D,E,K) ∧
    ∀ f g, entry_sat_l(f,g,V) ↔ f ∈ D ∧ g ∈ D ∧ rowLe_sat_l(E,L,f,g)⟫

variable (M : Structure.{u}) in
set_predicate BelowBoth_d / belowBoth_m (u c f g L) bound in M :=
  ⟪∀ x y, entry_sat_l(c,x,f) → entry_sat_l(c,y,g) → entry_sat_l(u,x,L) ∧ entry_sat_l(u,y,L)⟫

variable (labels : Cond_order_d M K L K) (ha : M.mem a K) (great : ∀ t, M.mem t K → ent t a L)
    (rows : RowPower_d pairs E K L D V)

include labels rows in
theoremₛ rows_order : Cond_order_d M D V D := by
  constructor
  · intro f hf
    have ff := (rows.1 f).mp hf
    refine (rows.2 f f).mpr ⟨hf,hf,?_⟩
    intro i _ x y ix iy
    have eq := ff.1.2 i x y ix iy
    subst y
    exact labels.refl x (ff.output_mem_of_pairMember ix)
  · intro f g h hf hg hh fg gh
    exact (rows.2 f h).mpr ⟨hf,hh,row_trans Z labels ((rows.1 h).mp hh) ((rows.1 g).mp hg)
      ((rows.1 f).mp hf) ((rows.2 f g).mp fg).2.2 ((rows.2 g h).mp gh).2.2⟩
  exact fun f _ bad => (KP.mem_irrefl_d kp D ((rows.2 f D).mp bad).2.1).elim

include labels ha great in
theoremₛ row_power (E : M.Domain) :
    ∃ D V b, RowPower_d pairs E K L D V ∧ Cond_order_d M D V D ∧ M.mem b D ∧
      (∀ i, M.mem i E → ent i a b) ∧ ∀ f, M.mem f D → ent f b V := by
  obtainₛ D,space := ⟪E ⟶ K⟫ using pairs
  obtainₛ V,_rel,read := ⟪f,g ∈ D | rowLe_sat_l(E,L,f,g)⟫ using pairs
  obtainₛ b,fb,atB := ⟪i ∈ E ↦ x ∈ K | x = a⟫ using pairs
  have rows : RowPower_d pairs E K L D V := ⟨space,read⟩
  have hb := (space b).mpr fb
  refine ⟨D,V,b,rows,rows_order Z labels rows,hb,fun i hi => (atB i a).mpr ⟨hi,rfl⟩,?_⟩
  intro f hf
  refine (read f b).mpr ⟨hf,hb,?_⟩
  intro i _ x y ix iy
  exact ((atB i y).mp iy).2.symm ▸ great x (((space f).mp hf).output_mem_of_pairMember ix)

include rows in
theoremₛ rows_compatible (hf : M.mem f D) (hg : M.mem g D)
    (cmp : ∀ c, M.mem c E → ∀ x y, ent c x f → ent c y g → Cmp_d M K L K x y) :
    Cmp_d M D V D f g := by
  have ff := (rows.1 f).mp hf
  have fg := (rows.1 g).mp hg
  let ρ := (((Definable.nilEnv f).push L).push g).push f
  let φ : BinarySchema 3 := {code := closedₛ[belowBoth_m_freeClosed] belowBoth_m}
  have read c u : φ.denote ρ c u ↔ BelowBoth_d M u c f g L :=
    readₛ belowBoth_sat_l M Z.1 ((ρ.push c).push u)
  obtain_dep ⟨h,fh,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := E) (Y := K) (by
    intro c hc
    obtain_dep ⟨x,_,cx⟩ := ff.2.2 c hc
    obtain_dep ⟨y,_,cy⟩ := fg.2.2 c hc
    obtain_dep ⟨u,ux,uy⟩ := cmp c hc x y cx cy
    refine ⟨u,ux.1,(read c u).mpr ?_⟩
    intro i j ci cj
    exact ⟨ff.1.2 c x i cx ci ▸ ux.2.2,fg.1.2 c y j cy cj ▸ uy⟩)
  have hh := (rows.1 h).mpr fh
  refine ⟨h,⟨hh,proper Z hh,(rows.2 h f).mpr ⟨hh,hf,?_⟩⟩,(rows.2 h g).mpr ⟨hh,hg,?_⟩⟩
  · intro c hc u x cu cx
    obtain_dep ⟨y,_,cy⟩ := fg.2.2 c hc
    exact ((read c u).mp (law c u cu) x y cx cy).1
  intro c hc u y cu cy
  obtain_dep ⟨x,_,cx⟩ := ff.2.2 c hc
  exact ((read c u).mp (law c u cu) x y cx cy).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
