import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Prune

/-! # From a uniform table on a club to weak square

An accumulation point of a cut is an accumulation point of the original
club. Thus every retained entry has all its cuts retained, including
those that were not separately selected at their own level.
截面的积点仍是原 club 的积点。保留的每一条 club 的所有截面均被保留。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}

open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Width
open InfinitaryCombinatorics.Jensen.Square

variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

variable {Γ γ τ σ : M.Domain}

theoremₛ ExactOn.weak (board : ExactOn I w χ μ Γ Q)
    (hw : M.IsOmega w) (wc : M.mem w χ) (inf : M.IsInfiniteCardinal I w χ)
    (reg : M.IsRegularCardinal I μ) : WeakAt Z χ μ := by
  have mo := reg.isCardinal.1
  haveₛ⟨S,lim⟩ := limits Z μ mo
  haveₛ⟨F,G,T,fn,read⟩ := board.prune C hw wc inf reg lim
  obtainₛ P,pow := ⟪𝒫(μ)⟫ via Z
  obtainₛ R,fam := ⟪𝒫(P)⟫ via Z
  refine ⟨S,lim,G,P,R,pow,fam,?_,?_⟩
  · apply (fn0_of_function_l k fn).retarget_l
    intro γ O go
    have gm := ((lim γ).mp (fn.input_mem_of_pairMember go)).1
    apply (fam O).mpr
    intro D h
    have sub := ((read γ O go).2.2.1 D h).1.1.1.1
    exact (pow D).mpr fun x xd => mo.transitive γ gm x (sub x xd)
  intro γ O go
  have gm := ((lim γ).mp (fn.input_mem_of_pairMember go)).1
  have og := mo.mem gm
  have row := read γ O go
  refine ⟨row.1,row.2.1,?_⟩
  intro D h
  haveₛ⟨short,tr⟩ := row.2.2.1 D h
  haveₛ⟨τ,r,rank,le⟩ := short.2
  have club := club_iff.mpr short.1
  refine ⟨club,(short_iff_rank Z inf.1.1 og club.1).mpr ⟨τ,r,le,rank⟩,?_⟩
  intro β acc
  have bg := acc.1
  have bm := mo.transitive γ gm β bg
  have ac := (acc_iff bg).mp acc
  have bs := (lim β).mpr ((limit_iff mo bm).mpr (ac.limit_l (og.mem bg)))
  haveₛ⟨A,_,ba⟩ := fn.2.2 β bs
  haveₛ⟨U,bu,take⟩ := (read β A ba).2.2.2
  haveₛ⟨B,b,cut⟩ := tr β bg ac U bu
  exact ⟨bs,A,B,ba,take B b (tr.cut C og bg cut),cut⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
