import Formalizations.UniversalNull.PrefixTable

/-! Count the spatial maps by their finite tables, allowing the bound on
keys and both prefix lengths to vary inside the model. -/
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

theoremₛ transfer_table (prod : M.IsCartesianProduct pairs X w P)
    (fp : Pieces_d pairs w P X N f) (gp : Pieces_d pairs w P X N g)
    (ft : Table_d pairs w P N f T) (gt : Table_d pairs w P N g T)
    (rs : ent r s f) : ent r s g := by
  obtain_dep ⟨k,hk,x,hx,rx⟩ := (prod r).mp (fp.1.1.1.input_mem_of_pairMember rs)
  obtain_dep ⟨l,hl,y,hy,sy⟩ := (prod s).mp (fp.1.1.1.output_mem_of_pairMember rs)
  have xy : Point_d M f k x l y := ⟨r,s,rx,sy,rs⟩
  have target : Point_d M g k x l y := by
    by_cases hn : M.mem k N
    · exact (gt k hn x hx l hl y hy).mpr ((ft k hn x hx l hl y hy).mp xy)
    obtain_dep ⟨j,_,v,_,xv⟩ := point_at Z prod gp hk hx
    obtain ⟨rfl,rfl⟩ := (fp.2 k x l y xy).1 (.inl hn)
    obtain ⟨rfl,rfl⟩ := (gp.2 k x j v xv).1 (.inl hn)
    exact xv
  obtain_dep ⟨u,v,ux,vy,uv⟩ := target
  exact (pairs).unique ux rx ▸ (pairs).unique vy sy ▸ uv

theoremₛ same_table (prod : M.IsCartesianProduct pairs X w P)
    (fp : Pieces_d pairs w P X N f) (gp : Pieces_d pairs w P X N g)
    (ft : Table_d pairs w P N f T) (gt : Table_d pairs w P N g T) : f = g := by
  apply fp.1.1.1.1.1.eq_of_pairMember_iff Z.1 gp.1.1.1.1.1
  exact fun _ _ => ⟨transfer_table Z prod fp gp ft gt,transfer_table Z prod gp fp gt ft⟩

theoremₛ count_maps (hw : M.IsOmega w) (prod : M.IsCartesianProduct pairs X w P)
    (cover : ∀ f, M.mem f F → ∃ n, M.mem n w ∧ Pieces_d pairs w P X n f) :
    card F w := by
  let η := (((Definable.nilEnv w).push w).push P).push X
  let φ : BinarySchema 3 := {
    code := closedₛ pieces_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read n f : φ.denote η n f ↔ Pieces_d pairs w P X n f :=
    readₛ pieces_sat_l pairs Z.1 ((η.push n).push f) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest
  refine ZFC.countable_cover_l pairs Z hw φ η (CantorMass.refl Z w) ?_ ?_
  · intro n hn B cut
    obtainₛ W,pw := ⟪𝒫(n)⟫
    obtainₛ I,nw := ⟪n × W⟫ using pairs
    obtainₛ J,ni := ⟪n × I⟫ using pairs
    obtainₛ K,jj := ⟪J × J⟫ using pairs
    obtainₛ U,pu := ⟪𝒫(K)⟫
    have fj := ZF.finite_product_l pairs zf hw ⟨n,hn,CantorMass.refl Z n⟩
      (ZF.finite_product_l pairs zf hw ⟨n,hn,CantorMass.refl Z n⟩ (small_words Z hw hn pw) nw) ni
    obtain_dep ⟨m,hm,le⟩ := ZF.finite_power_l zf pairs hw (ZF.finite_product_l pairs zf hw fj fj jj) pu
    let ρ := (((Definable.nilEnv w).push w).push P).push n
    let ψ : BinarySchema 3 := {
      code := closedₛ table_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have spec f t : ψ.denote ρ f t ↔ Table_d pairs w P n f t :=
      readₛ table_sat_l pairs Z.1 ((ρ.push f).push t) (.bound 4) (.bound 3)
        (.bound 2) (.bound 1) .newest
    have part f (hf : M.mem f B) := (read n f).mp ((cut f).mp hf).2
    obtain_dep ⟨r,fn,law⟩ := ZFC.uniformize_formula_l pairs Z ψ ρ (X := B) (Y := U) (by
      intro f hf
      obtain_dep ⟨t,sub,code⟩ := table Z hw hn (part f hf) pw nw ni jj
      exact ⟨t,(pu t).mpr sub,(spec f t).mpr code⟩)
    exact CantorMass.trans Z ⟨r,fn,fun f g t ft gt => same_table Z prod
      (part f (fn.input_mem_of_pairMember ft)) (part g (fn.input_mem_of_pairMember gt))
      ((spec f t).mp (law f t ft)) ((spec g t).mp (law g t gt))⟩
      (CantorMass.trans Z le (CantorMass.inc Z ((hw.isOrdinal kp).transitive.memberSubset hm)))
  intro f hf
  obtain_dep ⟨n,hn,fp⟩ := cover f hf
  exact ⟨n,hn,(read n f).mpr fp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
