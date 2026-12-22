import Formalizations.UniversalNull.PrefixPlacement

/-! Subdivide every selected cell, reserving the all-zero continuation
in each. Every source is indexed by its canonical internal word. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

section
variable (M : Structure.{u})
set_predicate Selected_d / selected_m (P L j Y) in M :=
  ⟪∀ k ∈ L, ∀ x ∈ P, ∀ y ∈ P, CantorMass.agree_sat_l(j,x,y) →
    (entry_sat_l(k,x,Y) ↔ entry_sat_l(k,y,Y))⟫

set_predicate Sources_d / sources_m (L j m Y C) in M :=
  ⟪∀ c, c ∈ C ↔ ∃ k ∈ L, ∃ a, a ⊆ m ∧ entry_sat_l(k,a,Y) ∧
    (∃ s ∈ a, s ∉ j) ∧ tile_sat_l(c,k,m,a)⟫
end

theoremₛ sources (hw : M.IsOmega w) (hL : M.mem L w) (hm : M.mem m w)
    (j Y : M.Domain) : ∃ C, Finite_d pairs w C ∧ Sources_d M L j m Y C := by
  obtainₛ W,pw := ⟪𝒫(m)⟫
  obtain_dep ⟨B,suc,hB⟩ := hw.1.2 m hm
  obtainₛ I,bw := ⟪B × W⟫ using pairs
  obtainₛ J,li := ⟪L × I⟫ using pairs
  have fj := ZF.finite_product_l pairs zf hw ⟨L,hL,CantorMass.refl Z L⟩
    (ZF.finite_product_l pairs zf hw ⟨B,hB,CantorMass.refl Z B⟩ (small_words Z hw hm pw) bw) li
  obtainₛ C,cut := ⟪c ∈ J | ∃ k ∈ L, ∃ a, a ⊆ m ∧ entry_sat_l(k,a,Y) ∧
    (∃ s ∈ a, s ∉ j) ∧ tile_sat_l(c,k,m,a)⟫
  refine ⟨C,ZF.finite_subset_l pairs zf fj (fun c h => ((cut c).mp h).1),
    fun c => (cut c).trans ⟨And.right,?_⟩⟩
  intro src
  refine ⟨?_,src⟩
  obtain_dep ⟨k,hk,a,am,_,_,u,cu,ua⟩ := src
  exact (li c).mpr ⟨k,hk,u,(bw u).mpr ⟨m,suc.predecessor_mem,a,(pw a).mpr am,ua⟩,cu⟩

theoremₛ source_info (src : Sources_d M L j m Y C) (hc : M.mem c C) (ct : Tile_d M c k i a) :
    M.mem k L ∧ i = m ∧ M.MemberSubset a m ∧ ent k a Y ∧ ∃ s, M.mem s a ∧ ¬ M.mem s j := by
  obtain_dep ⟨l,hl,b,bm,lb,off,t⟩ := (src c).mp hc
  obtain ⟨rfl,rfl,rfl⟩ := tile_unique ct t
  exact ⟨hl,rfl,bm,lb,off⟩

include Z in
theoremₛ layout (hw : M.IsOmega w) (hL : M.mem L w) (hm : M.mem m w)
    (nm : M.MemberSubset n m) (src : Sources_d M L j m Y C) (P : M.Domain) :
    ∃ N, M.mem N w ∧ Layout_d M P n N C := by
  obtain_dep ⟨B,suc,hB⟩ := hw.1.2 m hm
  obtain_dep ⟨N,hN,ln,bn⟩ := join_nat Z hw hL hB
  refine ⟨N,hN,?_,?_⟩
  · intro c hc
    obtain_dep ⟨k,hk,a,_,_,_,ct⟩ := (src c).mp hc
    exact ⟨k,ln k hk,m,bn m suc.predecessor_mem,a,ct,nm⟩
  rintro c hc d hd k x _ ⟨i,a,ct,ax⟩ ⟨l,b,dt,bx⟩
  obtain ⟨_,rfl,am,_⟩ := source_info src hc ct
  obtain ⟨_,eq,bm,_⟩ := source_info src hd dt
  subst l
  have eq := same_on Z (link ax (flip bx)) am bm
  subst b
  exact tile_eq Z ct dt

include Z in
theoremₛ covered (hw : M.IsOmega w) (power : pow P w) (hm : M.mem m w)
    (jm : M.MemberSubset j m) (sel : Selected_d M P L j Y) (src : Sources_d M L j m Y C)
    (hk : M.mem k L) (hx : M.mem x P) :
    (∃ c, M.mem c C ∧ Covers_d M c k x) ↔ ent k x Y ∧
      ∃ s, M.mem s m ∧ M.mem s x ∧ ¬ M.mem s j := by
  have real a (am : M.MemberSubset a m) := (power a).mpr
    (fun i h => (hw.isOrdinal kp).transitive m hm i (am i h))
  constructor
  · rintro ⟨c,hc,i,a,ct,ax⟩
    obtain_dep ⟨_,rfl,am,ka,s,sa,sj⟩ := source_info src hc ct
    exact ⟨(sel k hk a (real a am) x hx (trim jm ax)).mp ka,s,am s sa,(ax s (am s sa)).mp sa,sj⟩
  rintro ⟨kx,s,sm,sx,sj⟩
  obtain_dep ⟨a,_,am,_,_,pa⟩ := decompose Z m x
  obtain_dep ⟨u,ua⟩ := (pairs).total m a
  obtain_dep ⟨c,cu⟩ := (pairs).total k u
  have ct : Tile_d M c k m a := ⟨u,cu,ua⟩
  have ax := patch_on pa
  exact ⟨c,(src c).mpr ⟨k,hk,a,am,(sel k hk a (real a am) x hx (trim jm ax)).mpr kx,
    ⟨s,(ax s sm).mpr sx,sj⟩,ct⟩,m,a,ct,ax⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
