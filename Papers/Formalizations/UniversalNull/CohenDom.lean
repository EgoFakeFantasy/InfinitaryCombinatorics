import Formalizations.UniversalNull.CohenFast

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
variable (alphabet : prod Y T w)
    (strings : ∀ p, M.mem p F ↔ Fn_d pairs w w Y p)
    (ord : Cond_order_d M B R z) (ed : M.MemberSubset e B) (dd : M.MemberSubset d B)
local_alias "step" => ord.trans
variable (grid : CohenGrid_d M e d R F L)

include hw alphabet strings ord ed dd grid in
theoremₛ cohen_number (hc : M.mem c T) :
    ∃ C, Total_d M w e R C ∧ Fast_d M w e e d R C := by
  obtainₛ I,pr := ⟪w × w⟫ using pairs
  obtainₛ E,join := ⟪I ∪ e⟫
  obtainₛ C,_gr,law := ⟪t,x ∈ E | ∃ i ∈ w, ∃ n ∈ w, kpair_sat_l(t,i,n) ∧
    ∃ b ∈ T, letter_sat_l(e,d,F,L,i,b,n,x)⟫ using pairs
  have read (i n x : M.Domain) (hi : M.mem i w) (hn : M.mem n w) (hx : M.mem x e) :
      Answer_d M C i n x ↔ ∃ b, M.mem b T ∧ Letter_d M e d F L i b n x := by
    constructor
    · rintro ⟨t,kt,tx⟩
      obtain_dep ⟨_,_,i',_,n',_,kt',out⟩ := (law t x).mp tx
      obtain_dep ⟨rfl,rfl⟩ := kpair_injective_l M kt kt'
      exact out
    intro h
    obtain_dep ⟨t,kt⟩ := (pairs).total i n
    exact ⟨t,kt,(law t x).mpr ⟨(join t).mpr (.inl ((pr t).mpr ⟨i,hi,n,hn,kt⟩)),
      (join x).mpr (.inr hx),i,hi,n,hn,kt,h⟩⟩
  have put (a p x : M.Domain) (cell : Cell_d M e d F L a p x) i (hi : M.mem i w)
      (empty : ¬ ∃ y, ent i y p) n (hn : M.mem n w) :
      ∃ r, M.mem r e ∧ ent r x R ∧ Answer_d M C i n r := by
    have ha := cell.2.1
    obtain_dep ⟨y,q,t,cy,yx,h,iq⟩ := fill_coord Z hw alphabet strings grid cell ha
      (ord.refl a (dd a ha)) hi empty hc hn
    exact ⟨y,cy.1,yx,(read i n y hi hn cy.1).mpr ⟨c,hc,a,q,t,cy,h,iq⟩⟩
  refine ⟨C,⟨?_,?_⟩,cohen_fast Z hw strings ord ed dd grid put⟩
  · intro i hi u hu
    obtain_dep ⟨a,p,x,cell,xu⟩ := grid.1 u hu
    by_cases used : ∃ y, ent i y p
    · obtain_dep ⟨y,iy⟩ := used
      have hy := (((strings p).mp cell.2.2.1).1.2 i y iy).2
      obtain_dep ⟨b,hb,n,hn,ky⟩ := (alphabet y).mp hy
      exact ⟨x,cell.1,xu,n,hn,(read i n x hi hn cell.1).mpr ⟨b,hb,a,p,y,cell,ky,iy⟩⟩
    obtain_dep ⟨r,hr,rx,out⟩ := put a p x cell i hi used i hi
    exact ⟨r,hr,(step) r x u (ed r hr) (ed x cell.1) (ed u hu) rx xu,i,hi,out⟩
  rintro r hr i hi m hm n hn ⟨x,hx,rx,ix⟩ ⟨y,hy,ry,iy⟩
  obtain_dep ⟨_,_,one⟩ := (read i m x hi hm hx).mp ix
  obtain_dep ⟨_,_,two⟩ := (read i n y hi hn hy).mp iy
  exact (same_letter grid hr one two rx ry).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
