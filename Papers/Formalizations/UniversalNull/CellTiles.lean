import Formalizations.UniversalNull.CellShrink
import Formalizations.UniversalNull.PrefixTargets

/-! Choose one internally bounded list of tiles coding a row.
The prefix representing a particular cell need not be unique. -/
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

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate CellTile_d / cellTile_m (u c Q N P w) in M using I₀ :=
  ⟪∃ A, entry_sat_l(c,A,Q) ∧ ∃ k ∈ N, ∃ n ∈ N, ∃ a ∈ P,
    tile_sat_l(u,k,n,a) ∧ keyTube_sat_l(w,P,k,n,a,A)⟫
set_predicate TilePick_d / tilePick_m (u c Q N P w) bound in M using I₀ :=
  ⟪cellTile_sat_l(u,c,Q,N,P,w)⟫
set_predicate TileBound_d / tileBound_m (N c Q P w) bound in M using I₀ :=
  ⟪∃ u, cellTile_sat_l(u,c,Q,N,P,w)⟫
set_predicate TileRow_d / tileRow_m (w P E Q N f) in M using I₀ :=
  ⟪(∃ D, Formula.satisfies_isFunctionFromTo_iff(f,E,D)) ∧
    ∀ c u, entry_sat_l(c,u,f) → cellTile_sat_l(u,c,Q,N,P,w)⟫
end

theoremₛ grow_tile (tile : CellTile_d pairs u c Q N P w) (nm : M.MemberSubset N m) :
    CellTile_d pairs u c Q m P w := by
  obtain_dep ⟨A,ca,k,hk,n,hn,a,ha,ct,tube⟩ := tile
  exact ⟨A,ca,k,nm k hk,n,nm n hn,a,ha,ct,tube⟩

theoremₛ grow_row (row : TileRow_d pairs w P E Q N f) (nm : M.MemberSubset N m) :
    TileRow_d pairs w P E Q m f :=
  ⟨row.1,fun c u h => grow_tile Z (row.2 c u h) nm⟩

include hw fe in
theoremₛ cell_tiles (row : CellRow_d pairs w P E Q) :
    ∃ N f, M.mem N w ∧ TileRow_d pairs w P E Q N f := by
  let ρ := (((Definable.nilEnv w).push w).push P).push Q
  let φ : BinarySchema 3 := {code := closedₛ[tileBound_m_freeClosed] tileBound_m}
  have goal c n : φ.denote ρ c n ↔ TileBound_d pairs n c Q P w :=
    readₛ tileBound_sat_l pairs Z.1 ((ρ.push c).push n)
  obtain_dep ⟨_,_,ff⟩ := row.1
  obtain_dep ⟨N,hN,bound⟩ := finite_threshold Z hw fe φ ρ (by
    intro c hc
    obtain_dep ⟨A,_,ca⟩ := ff.2.2 c hc
    obtain_dep ⟨k,hk,n,hn,a,ha,cell⟩ := row.2.1 c A ca
    obtain_dep ⟨l,hl,kl,nl⟩ := above_two Z hw hk hn
    obtain_dep ⟨v,va⟩ := (pairs).total n a
    obtain_dep ⟨u,uv⟩ := (pairs).total k v
    exact ⟨l,hl,(goal c l).mpr ⟨u,A,ca,k,kl,n,nl,a,ha,⟨v,uv,va⟩,cell⟩⟩)
  obtainₛ L,np := ⟪N × P⟫ using pairs
  obtainₛ D',nl := ⟪N × L⟫ using pairs
  let δ := (((((Definable.nilEnv w).push w).push P).push N).push Q)
  let ψ : BinarySchema 4 := {code := closedₛ[tilePick_m_freeClosed] tilePick_m}
  have code c u : ψ.denote δ c u ↔ CellTile_d pairs u c Q N P w :=
    readₛ tilePick_sat_l pairs Z.1 ((δ.push c).push u)
  obtain_dep ⟨f,fn,ok⟩ := ZFC.uniformize_formula_l pairs Z ψ δ (X := E) (Y := D') (by
    intro c hc
    obtain_dep ⟨l,_,ln,h⟩ := bound c hc
    obtain_dep ⟨u,tile⟩ := (goal c l).mp h
    have here := grow_tile Z tile (((hw.isOrdinal kp).mem hN).transitive.memberSubset ln)
    refine ⟨u,?_,(code c u).mpr here⟩
    obtain_dep ⟨_,_,k,hk,n,hn,a,ha,⟨v,uv,va⟩,_⟩ := here
    exact (nl u).mpr ⟨k,hk,v,(np v).mpr ⟨n,hn,a,ha,va⟩,uv⟩)
  exact ⟨N,f,hN,⟨D',fn⟩,fun c u h => (code c u).mp (ok c u h)⟩

include hw py in
theoremₛ tile_separates (row : CellRow_d pairs w P E Q) (hN : M.mem N w)
    (tiles : TileRow_d pairs w P E Q N f) (cu : ent c u f) (dv : ent d v f)
    (hx : M.mem x P) (ux : Covers_d M u k x) (vx : Covers_d M v k x) : c = d := by
  obtain_dep ⟨A,ca,l,hl,_,_,_,_,ct,ta⟩ := tiles.2 c u cu
  obtain_dep ⟨B,db,j,_,_,_,_,_,dt,tb⟩ := tiles.2 d v dv
  obtain ⟨rfl,ag⟩ := footprint ct ux
  obtain ⟨rfl,bg⟩ := footprint dt vx
  obtain_dep ⟨y,hy,xy⟩ := unary_make Z hw py ((hw.isOrdinal kp).transitive _ hN _ hl) x
  exact Z.1.eq_of_same_members _ _ (row.2.2 c d A B y ca db
    ((ta y).mpr ⟨hy,x,hx,xy,ag⟩) ((tb y).mpr ⟨hy,x,hx,xy,bg⟩))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
