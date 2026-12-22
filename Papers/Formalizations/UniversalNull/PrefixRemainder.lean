import Formalizations.UniversalNull.PrefixLayout

/-! At depth j+d the uncovered part of each selected j-cell is
one non-null clopen cylinder of mass at most 2^(-(j+d)). -/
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

theoremₛ tube_positive (hw : M.IsOmega w) (power : pow P w) (hm : M.mem m w)
    (cyl : Tube_d M P m a U) : ¬ Null_d pairs w P U := by
  have slice : Slice_d pairs w P m a P U := by
    intro x
    refine (cyl x).trans ⟨fun h => ⟨h.1,strip Z hw power h.2⟩,?_⟩
    rintro ⟨hx,t,_,tx⟩
    exact ⟨hx,tx.1⟩
  exact fun h => CantorMass.proper Z hw power
    ((null_slice Z hw power hm (fun _ h => h) slice).mpr h)

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Remainder_d / remainder_m (w P L j m Y C) in M using K₀ :=
  ⟪∀ k ∈ L, ∀ x ∈ P, entry_sat_l(k,x,Y) →
    (∃ c ∈ C, ∃ a, tile_sat_l(c,k,m,a) ∧ CantorMass.agree_sat_l(j,x,a)) ∧
    ∃ U, clopen_sat_l(w,P,U) ∧ ¬ CantorMass.null_sat_l(w,P,U) ∧ CantorMass.light_sat_l(w,P,m,U) ∧
      (∀ y, y ∈ U ↔ y ∈ P ∧ CantorMass.agree_sat_l(j,x,y) ∧
        ¬ ∃ c ∈ C, covers_sat_l(c,k,y))⟫

theoremₛ remainder (hw : M.IsOmega w) (power : pow P w) (hm : M.mem m w) (lt : M.mem j m)
    (sel : Selected_d M P L j Y) (src : Sources_d M L j m Y C) :
    Remainder_d pairs w P L j m Y C := by
  intro k hk x hx kx
  have wo := hw.isOrdinal kp
  have jm := (wo.mem hm).transitive.memberSubset lt
  obtain_dep ⟨a,_,aj,_,_,pa⟩ := decompose Z j x
  have ax := patch_on pa
  constructor
  · obtain_dep ⟨b,pb⟩ := patch Z j a m
    have bm := patch_sub pb (fun i h => jm i (aj i h)) (fun _ h => h)
    have bp := (power b).mpr (fun i h => wo.transitive m hm i (bm i h))
    have xb := link (flip ax) (patch_on pb)
    have kb := (sel k hk x hx b bp xb).mp kx
    obtain_dep ⟨u,ub⟩ := (pairs).total m b
    obtain_dep ⟨c,cu⟩ := (pairs).total k u
    have ct : Tile_d M c k m b := ⟨u,cu,ub⟩
    have no := KP.mem_irrefl_d kp j
    exact ⟨c,(src c).mpr ⟨k,hk,b,bm,kb,⟨j,(pb j).mpr (.inr ⟨lt,no⟩),no⟩,ct⟩,b,ct,xb⟩
  obtain_dep ⟨U,cyl⟩ := tube Z P m a
  refine ⟨U,clopen_tube hm cyl,tube_positive Z hw power hm cyl,
    light Z P (tube_bits Z hw power hm (fun _ h => h) (CantorMass.refl Z m) cyl),?_⟩
  intro y
  constructor
  · intro yu
    obtain ⟨hy,ay⟩ := (cyl y).mp yu
    refine ⟨hy,link (flip ax) (trim jm ay),?_⟩
    intro h
    obtain_dep ⟨_,s,sm,sy,sj⟩ := (covered Z hw power hm jm sel src hk hy).mp h
    exact sj (aj s ((ay s sm).mpr sy))
  rintro ⟨hy,xy,miss⟩
  refine (cyl y).mpr ⟨hy,?_⟩
  intro s sm
  by_cases sj : M.mem s j
  · exact link ax xy s sj
  have ky := (sel k hk x hx y hy xy).mp kx
  exact ⟨fun sa => (sj (aj s sa)).elim,fun sy =>
    (miss ((covered Z hw power hm jm sel src hk hy).mpr ⟨ky,s,sm,sy,sj⟩)).elim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
