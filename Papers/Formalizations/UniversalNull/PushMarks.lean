import Formalizations.UniversalNull.PushTags
import Formalizations.UniversalNull.AppendedRank
import Formalizations.UniversalNull.DiagramMarks

/-! Transport each old lower algebra on serials and append the image of the whole old top as the final lower algebra. -/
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

variable (M : Structure.{u}) in
set_predicate PushedMarks_d / pushedMarks_m (I Q θ f F g J O) in M :=
  ⟪(∀ j, j ∈ J ↔ j ∈ I ∨ Formula.satisfies_extensionalEq_iff_eq(j,θ)) ∧
    ∀ j p, entry_sat_l(j,p,O) ↔ j ∈ J ∧ ∃ q x y, entry_sat_l(q,x,f) ∧ entry_sat_l(x,y,F) ∧
      entry_sat_l(p,y,g) ∧ (Formula.satisfies_extensionalEq_iff_eq(j,θ) ∨ entry_sat_l(j,q,Q))⟫

include dst in
theoremₛ push_marks (I Q θ f F : M.Domain) :
    ∃ J O, PushedMarks_d M I Q θ f F g J O ∧ M.IsSetRelation pairs O := by
  obtainₛ P,one := ⟪{θ}⟫
  obtainₛ J,both := ⟪I ∪ P⟫
  obtainₛ C,sum := ⟪J ∪ E₁⟫
  obtainₛ O,gr,law := ⟪j,p ∈ C | j ∈ J ∧ ∃ q x y, entry_sat_l(q,x,f) ∧ entry_sat_l(x,y,F) ∧
      entry_sat_l(p,y,g) ∧ (j = θ ∨ entry_sat_l(j,q,Q))⟫ using pairs
  refine ⟨J,O,⟨fun j => (both j).trans (or_congr Iff.rfl (one _)),?_⟩,gr.1⟩
  intro j p
  refine (law _ _).trans ⟨fun h => h.2.2,?_⟩
  rintro ⟨hj,q,x,y,qx,xy,py,old⟩
  exact ⟨(sum _).mpr (.inl hj),(sum _).mpr (.inr (dst.1.1.input_mem_of_pairMember py)),
    hj,q,x,y,qx,xy,py,old⟩

variable (rows : PushedMarks_d M I Q θ f F g J O)

include num hom dst rows in
theoremₛ last_row (py : ent p y g) :
    ent θ p O ↔ ∃ x, ent x y F := by
  constructor
  · intro mp
    obtain_dep ⟨_,q,x,t,_,xt,pt,_⟩ := (rows.2 _ _).mp mp
    exact ⟨x,dst.1.1.1.2 _ _ _ pt py ▸ xt⟩
  rintro ⟨x,xy⟩
  have ne : x ≠ o := by
    intro eq
    exact dst.2.1 _ _ py (hom.function.1.2 _ _ _ (eq ▸ xy) hom.zero)
  obtain_dep ⟨q,qx⟩ := num.2.2.1 _ (hom.function.input_mem_of_pairMember xy) ne
  exact (rows.2 _ _).mpr ⟨(rows.1 _).mpr (.inr rfl),q,x,y,qx,xy,py,.inl rfl⟩

include src ins num dst rk newpos matchold sent high read fits rows in
theoremₛ earlier_rows (j : M.Domain) (hj : M.mem j J) (hn : M.mem n j)
    (hp : M.mem p E₁) (pn : ent p n l) : ent j p O := by
  have th := rk.2.1.1.1.output_mem_of_pairMember newpos
  have old := (rows.1 _).mp hj
  have nth : M.mem n θ := old.elim (fun h => (rk.1.mem th).transitive _ (fits.1 _ h) _ hn)
    (fun eq => eq ▸ hn)
  obtain_dep ⟨α,_,an⟩ := rk.2.1.2 _ (rk.1.transitive _ th _ nth)
  have ar := matchold _ _ an nth
  have ay := (ins _).mpr (.inl (src.2.2.2.2.2.1.1.1.input_mem_of_pairMember ar))
  obtain_dep ⟨y,_,py⟩ := dst.1.1.2.2 _ hp
  have ag := (read _ _).mp ⟨p,n,py,pn,an⟩
  obtain_dep ⟨x,⟨q,m,qx,qm,am⟩,xy⟩ := (sent _ _).mp ((high.2.2 α ay y).mp ag)
  obtain rfl := src.2.2.2.2.2.1.1.1.1.2 _ _ _ ar am
  exact (rows.2 _ _).mpr ⟨hj,q,x,y,qx,xy,py,old.elim
    (fun ji => .inr (fits.2.2 _ ji _ hn q (num.1.1.input_mem_of_pairMember qx) qm)) Or.inl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
