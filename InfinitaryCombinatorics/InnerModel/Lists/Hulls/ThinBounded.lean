import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ThinChain

/-! # The full weak closure stays bounded

Choose one bound for each internal finite stage. Cofinality above omega
gives an omitted ordinal for the union.
逐步选择层内界，利用不可数共尾度给整个弱闭包找出遗漏的序数。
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

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

variable (e : Extensional M) in
set_predicate StageBelow / stageBelow_m (β f n b) in M using e :=
  ⟪∀ D, rd_entry0_sat_l(n,D,f) → ∀ x ∈ β, x ∈ D → x ∈ b⟫

variable (hw : M.IsOmega w) (cf : M.IsCofinality I ν β) (wn : M.mem w ν)
include C hw cf wn

theoremₛ thin_omits (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (cb : M.mem χ β) (cut : RegularCut (M := M) X β)
    (small : Ra_small_d k χ X D)
    (step : ∀ B, Ra_small_d k χ X B →
      ∃ R, Ra_small_d k χ X R ∧ ThinStep (M := M) G B R) :
    ∃ H, Ra_tclosed_d X G H ∧ M.MemberSubset D H ∧ ¬ M.MemberSubset β H := by
  haveₛ⟨S,f,fn,ok,start,inc,next⟩ := thin_sequence C hw small step
  haveₛ⟨H,cl,dh,all⟩ := thin_union C hw (ja_value_trans_l K₀ lx) fn ok start inc next
  let φ : BinarySchema 2 := ⟨closedₛ set! (b n β f) ⟪⌜stageBelow_m⌝ₚ(β,f,n,b)⟫⟩
  let e : Env M 2 := ⟨Fin.cases β (fun _ => f),fun _ => X⟩
  have sat n b : φ.denote e n b ↔ StageBelow (M := M) β f n b :=
    readₛ stageBelow_sat_l Z.1 ..
  haveₛ⟨g,fng,below⟩ := ZFC.uniformize_formula_l I C φ e (X := w) (Y := β) (by
    intro n nw
    haveₛ⟨B,bs,nb⟩ := fn.2.2 n nw
    haveₛ⟨b,bb,bound⟩ := bounded_small Z oa lx cb cut (ok B bs)
    refine ⟨b,bb,(sat n b).mpr ?_⟩
    intro R nr x xb xr
    obtain rfl := fn.1.2 n B R nb nr
    exact bound x xr xb)
  obtainₛ T,ran := ⟪ranₛ(g)⟫ via fng
  have sub : M.MemberSubset T β := fun _ h =>
    ((ran _).mp h).elim fun _ ny => fng.output_mem_of_pairMember ny
  have size := ZF.range_size_l I Z (hw.isOrdinal k)
    (ZF.exists_inclusionInjection Z I (fun _ h => h : M.MemberSubset w w)) fng ran
  haveₛ⟨y,yb,bound⟩ := (ZF.small_subset_bounded_l I Z cf sub wn size).exists_bound
  refine ⟨H,cl,dh,?_⟩
  intro fill
  haveₛ⟨i,B,ib,yB⟩ := all y (fill y yb)
  haveₛ⟨z,zb,iz⟩ := fng.2.2 i (fn.input_mem_of_pairMember ib)
  have yz := (sat i z).mp (below _ _ iz) B ib y yb yB
  rcases bound z ((ran z).mpr ⟨i,iz⟩) with eq | zy
  · exact KP.mem_irrefl_d k y (eq ▸ yz)
  exact KP.mem_irrefl_d k y ((cut.1.1.mem yb).transitive z zy y yz)

theoremₛ ThinGraph.not_fill (ord : Ra_ordered_d A X L) (lim : M.IsLimitOrdinal χ)
    (cb : M.mem χ β) (bx : M.MemberSubset β X) (cut : RegularCut (M := M) X β)
    (num : Ra_local_size_d χ β X) (succ : M.SuccessorOf s χ)
    (graph : ThinGraph (M := M) χ β A X L G) :
    ¬ PlainFill (M := M) X G s β := by
  rintro ⟨p,px,full⟩
  obtain ⟨⟨a,oa,lx⟩,γ,og,order⟩ := ord
  have cx := bx _ cb
  have base := ra_small_self_l Z oa lx cx
  haveₛ⟨E,sm,ce,xe⟩ := small_adjoin Z oa lx cx hw lim base cx
  haveₛ⟨D,d,ed,pd⟩ := small_adjoin Z oa lx cx hw lim sm px
  haveₛ⟨H,cl,dh,miss⟩ := thin_omits C hw cf wn oa lx cb cut d
    (fun _ small => small_thin_step Z oa lx cx hw lim og order cb bx cut num graph small)
  refine miss (full H cl ?_ (dh _ pd))
  intro x xs
  apply dh x
  apply ed x
  rcases (succ x).mp xs with xc | eq
  · exact ce _ xc
  exact (Z.1.eq_of_same_members _ _ eq).symm ▸ xe

omit hw cf wn in
theoremₛ numbered_down (cl : Rd_closed_d H) (low : M.MemberSubset χ H)
    (fh : M.mem f H) (inj : M.IsSetInjectionFromTo I f y χ) :
    M.MemberSubset y H := by
  intro x xy
  haveₛ⟨i,ic,xi⟩ := inj.1.2.2 x xy
  haveₛ⟨B,bh,fiber⟩ := cl.exists_l k .fiber fh (low i ic) fh
  apply cl.of_singleton_l bh
  intro z
  exact (fiber z).trans ⟨fun h => inj.2 z x i h xi,fun eq => eq.symm ▸ xi⟩

omit hw cf wn in
theoremₛ ThinGraph.down (graph : ThinGraph (M := M) χ β A X L G)
    (cl : Ra_tclosed_d X G H) (low : M.MemberSubset χ H)
    (yb : M.mem y β) (yh : M.mem y H) : M.MemberSubset y H := by
  haveₛ⟨f,fh,inj⟩ := graph.number Z cl yb yh
  exact numbered_down C cl.2.1 low fh inj

end InfinitaryCombinatorics.DoddJensen.Guessing
