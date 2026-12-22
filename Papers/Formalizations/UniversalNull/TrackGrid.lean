import Formalizations.UniversalNull.BoxColors

/-! A grid fixes the same number of bits on each track. Once the
tracks have separated, every block is a product of disjoint key cells. -/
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
variable (hn : M.mem n w)

section
variable (M : Structure.{u})
set_predicate GridEq_d / gridEq_m (w E J n u v) in M :=
  ⟪∀ c ∈ E, ∀ i ∈ n, ∀ k, bit_sat_l(J,c,i,w,k) → (k ∈ u ↔ k ∈ v)⟫
set_predicate GridBlock_d / gridBlock_m (w P E J n u I) in M :=
  ⟪∀ v, v ∈ I ↔ v ∈ P ∧ GridEq_d(w,E,J,n,u,v)⟫
end

include Z in
theoremₛ grid_block (w P E J n u : M.Domain) : ∃ I, GridBlock_d M w P E J n u I := by
  obtainₛ I,cut := ⟪v ∈ P | gridEq_sat_l(w,E,J,n,u,v)⟫
  exact ⟨I,cut⟩

include hw py hn in
theoremₛ tube_cell (kn : M.mem k n) (hx : M.mem x P) (xy : Unary_d pairs w k x y)
    (cyl : Tube_d M P n y A) : KeyCell_d pairs w P A := by
  obtain_dep ⟨j,hj,sj,tx⟩ := xy
  have wo := hw.isOrdinal kp
  have jn : M.MemberSubset j n := by
    intro i hi
    rcases (sj i).mp hi with h|eq
    · exact (wo.mem hn).transitive k kn i h
    exact (Z.1.eq_of_same_members _ _ eq).symm ▸ kn
  obtain_dep ⟨m,hm,nm⟩ := offset Z hw hj hn (fun h => KP.mem_irrefl_d kp n (jn n h))
  refine ⟨k,wo.transitive n hn k kn,m,hm,x,hx,?_⟩
  intro z
  rw [cyl z]
  constructor
  · rintro ⟨hz,ag⟩
    obtain_dep ⟨v,hv,tv⟩ := strip Z hw py (link tx.1 (trim jn ag))
    exact ⟨hz,v,hv,⟨j,hj,sj,tv⟩,(agreement Z hw hj hm nm tx tv).mpr ag⟩
  rintro ⟨hz,v,_,⟨i,_,si,tv⟩,ag⟩
  obtain rfl := si.eq Z.1 sj
  exact ⟨hz,(agreement Z hw hj hm nm tx tv).mp ag⟩

include Z hw py index hn in
theoremₛ grid_row (sep : SeparatedTapes_d M w E J n u)
    (grid : GridBlock_d M w P E J n u I) :
    ∃ Q, CellRow_d pairs w P E Q ∧ TrackBox_d M w P J Q I := by
  obtainₛ H,ph := ⟪𝒫(P)⟫
  obtainₛ Q,ff,read := ⟪c ∈ E ↦ A ∈ H | ∃ y ∈ P, tape_sat_l(w,J,c,w,u,y) ∧ tube_sat_l(P,n,y,A)⟫ using pairs
  case total =>
    intro c _
    obtain_dep ⟨y,hy,ty⟩ := read_track Z py index c u
    obtain_dep ⟨A,cyl⟩ := tube Z P n y
    exact ⟨A,y,hy,ty,cyl⟩
  case unique =>
    rintro c hc A B ⟨y,hy,ty,ta⟩ ⟨z,hz,tz,tb⟩
    obtain rfl := track_eq Z hw py index hc hy hz ty tz
    exact Z.1.eq_of_same_members A B fun x => (ta x).trans (tb x).symm
  case bound =>
    rintro _ A _ ⟨_,_,_,ta⟩
    exact (ph A).mpr fun x hx => ((ta x).mp hx).1
  have nw := (hw.isOrdinal kp).transitive n hn
  refine ⟨Q,⟨⟨H,ph,ff⟩,?_,?_⟩,?_⟩
  · intro c A ca
    obtain_dep ⟨hc,y,hy,ty,ta⟩ := (read c A).mp ca
    obtain_dep ⟨z,hz,tz,k,hk,x,hx,xz⟩ := decoded_tape Z hw py index hn sep hc
    obtain rfl := track_eq Z hw py index hc hy hz ty tz
    exact tube_cell Z hw py hn hk hx xz ta
  · intro c d A B x ca db xa xb
    obtain_dep ⟨hc,y,_,ty,ta⟩ := (read c A).mp ca
    obtain_dep ⟨hd,z,_,tz,tb⟩ := (read d B).mp db
    have yz := link ((ta x).mp xa).2 (flip ((tb x).mp xb).2)
    suffices eq : c = d from eq ▸ fun _ => Iff.rfl
    apply Classical.byContradiction
    intro ne
    apply sep c hc d hd
    intro i hi k l ik il
    rw [ty i (nw i hi) k ik,tz i (nw i hi) l il,yz i hi]
    exact ⟨Or.inr,fun h => h.resolve_left ne⟩
  intro v
  rw [grid v]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro eq c A ca x hx tx
    obtain_dep ⟨hc,y,_,ty,ta⟩ := (read c A).mp ca
    refine (ta x).mpr ⟨hx,?_⟩
    intro i hi
    obtain_dep ⟨k,_,ik⟩ := index.1 c hc i (nw i hi)
    exact (ty i (nw i hi) k ik).symm.trans ((eq c hc i hi k ik).trans (tx i (nw i hi) k ik))
  intro all c hc i hi k ik
  obtain_dep ⟨A,_,ca⟩ := ff.2.2 c hc
  obtain_dep ⟨_,y,_,ty,ta⟩ := (read c A).mp ca
  obtain_dep ⟨x,hx,tx⟩ := read_track Z py index c v
  exact (ty i (nw i hi) k ik).trans
    ((((ta x).mp (all c A ca x hx tx)).2 i hi).trans (tx i (nw i hi) k ik).symm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
