import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Prefixes
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Site

/-! # One parameter suffices at uncountable cofinality

If no single parameter works, choose one missing ordinal per internal
finite prefix. The omitted ordinals are bounded, contradicting the
initial segment property of every closed set containing that prefix.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {U₀ X₀ P g : M.Domain}
variable {L n m J R' Q A' H₀ : M.Domain}

variable {f ν : M.Domain}

theoremₛ one_parameter (hw : M.IsOmega w) (cf : M.IsCofinality I ν β) (wn : M.mem w ν)
    (px : M.mem p X) (full : Ra_tclosed_d X G X) (sx : M.MemberSubset s X)
    (dx : M.MemberSubset D X) (count : M.CardinalLessOrEqual I D w)
    (down : ∀ U, Ra_tclosed_d X G U → M.MemberSubset s U →
      ∀ y, M.mem y β → M.mem y U → M.MemberSubset y U)
    (generate : ∀ U, Ra_tclosed_d X G U → M.MemberSubset s U → M.MemberSubset D U → M.MemberSubset β U) :
    PlainFill (M := M) X G s β := by
  haveₛ⟨f,inj⟩ := count
  apply Classical.byContradiction
  intro no
  let φ : BinarySchema 5 := ⟨closedₛ set! (y n X G s D f) ⟪¬ ⌜prefixRead_m⌝ₚ(X,G,s,D,f,n,y)⟫⟩
  let ρ : Env M 5 := ⟨fun i => [X,G,s,D,f].get i,fun _ => X⟩
  have sat n y : φ.denote ρ n y ↔ ¬ PrefixRead (M := M) X G s D f n y :=
    by
      have plain : (⟨closedₛ prefixRead_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
          (.bound 1) .newest⟩ : BinarySchema 5).denote ρ n y ↔ PrefixRead (M := M) X G s D f n y :=
        readₛ prefixRead_sat_l Z.1 (k := k) ..
      exact not_congr plain
  haveₛ⟨g,fn,miss⟩ := ZFC.uniformize_formula_l I C φ ρ (X := w) (Y := β) (by
    intro n nw
    haveₛ⟨q,qx,r⟩ := pack_prefix Z hw full.2.1 px dx inj nw
    apply Classical.byContradiction
    intro bad
    exact no ⟨q,qx,fun U c su qu y yb => Classical.byContradiction fun out =>
      bad ⟨y,yb,(sat ..).mpr (fun read => out (read U c su (r U c.2.1 qu)))⟩⟩)
  obtainₛ B,ran := ⟪ranₛ(g)⟫ via fn
  have sub : M.MemberSubset B β := fun _ h =>
    ((ran _).mp h).elim fun _ ny => fn.output_mem_of_pairMember ny
  have size := ZF.range_size_l I Z (hw.isOrdinal k)
    (ZF.exists_inclusionInjection Z I (fun _ h => h : M.MemberSubset w w)) fn ran
  haveₛ⟨a,ab,bound⟩ := (ZF.small_subset_bounded_l I Z cf sub wn size).exists_bound
  haveₛ⟨n,nw,r⟩ := prefixes_cover Z hw full sx dx inj generate ab
  haveₛ⟨y,_,ny⟩ := fn.2.2 n nw
  apply (sat n y).mp (miss _ _ ny)
  intro U c su t
  have au := r U c su t
  rcases bound y ((ran _).mpr ⟨n,ny⟩) with eq | ya
  · exact eq.symm ▸ au
  exact down U c su _ ab au y ya

theoremₛ WindowSite.closed_down (site : WindowSite k w χ μ β s P X)
    (ord : Ra_ordered_d A X L) (ax : M.MemberSubset A X) (grade : Ra_grade_d k w A X L n G H)
    (cl : Ra_tclosed_d X G U) (su : M.MemberSubset s U)
    (yb : M.mem y β) (yu : M.mem y U) : M.MemberSubset y U := by
  have ob := site.cut.1.1
  rcases ob.compare_eq_l Z.1 site.cb yb with eq | lt | gt
  · subst y
    exact fun _ xc => su _ (site.ordinal.transitive _ site.cs _ xc)
  · haveₛ⟨a,oa,lx⟩ := ord.level
    haveₛ⟨g,og,ox⟩ := ord.order
    haveₛ⟨c,R,sx⟩ := spred_exists_l I Z ⟨y,cl.1 _ yu⟩ ax
    have sw := cl.skolem_l Z site.omega oa lx og ox sx grade (fun _ h => su _ (site.ws C _ h))
    haveₛ⟨_,_,sub⟩ := smdl_substructure_l I Z sx.1 cl.1 ⟨y,yu⟩
    have elem := sw.elementary_l Z site.omega oa lx og ox sx (fun _ _ => Iff.rfl) yu sub
    haveₛ⟨N,B,h,j,_,_,ln,_,iso,emb,bij,inv,_⟩ :=
      ra_sigma1_hull_collapse_l Z site.omega oa lx sx sub elem
    have tn := ja_value_trans_l K₀ ln
    have fix z (zs : M.mem z s) := (inv z z).mpr (iso.fixed_l Z tn su site.ordinal.transitive z zs)
    haveₛ⟨_,_,_,rows,all⟩ := site.charts
    haveₛ⟨_,_,xy⟩ := bij.2 y yu
    have low := (all.fixed Z rows emb tn (ord.trans_l Z)
      (fun _ h => fix _ (site.ordinal.transitive _ site.cs _ h)) (fix _ site.cs) ob yb lt xy).2
    exact fun _ h => bij.1.1.output_mem_of_pairMember (low _ h)
  exact fun _ h => su _ (site.ordinal.transitive _ site.cs _ ((ob.mem site.cb).transitive _ gt _ h))

end InfinitaryCombinatorics.DoddJensen.Guessing
