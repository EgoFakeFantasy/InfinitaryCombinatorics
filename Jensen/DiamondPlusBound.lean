import MorassTraceReflection
import MorassSmallReference

/-! # Bounding whole collapses at an infinite successor

Suppose a chart fixes μ and sends κ = μ⁺ to i. Once the target
height reaches a layer containing an injection i → μ, a higher
visible limit and one further ordinal, elementarity would pull
the injection back to κ → μ. This gives a uniform bound on the
*whole* collapsed carrier, independent of the target being guessed.
The predecessor μ may be ω or singular.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.DiamondPlus
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine
open InfinitaryCombinatorics.Jensen.Morass
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

open YesMetaZFC.SetTheory.Internal

structure Successor (Z : M.Models ZF) (ω μ κ : M.Domain) : Prop where
  base : Base Z ω κ
  inf : M.IsInfiniteCardinal (pairs Z) ω μ
  hartogs : M.IsHartogsNumber (pairs Z) κ μ

theoremₛ successor (Z : M.Models ZFC) (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal (pairs (ZFC.models_zf_l Z)) ω μ)
    (ht : M.IsHartogsNumber (pairs (ZFC.models_zf_l Z)) κ μ) :
    Successor (ZFC.models_zf_l Z) ω μ κ :=
  ⟨⟨Z,hw,(ht.2 _ (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l Z)))).mpr inf.2,
    ZFC.hartogs_regular_l _ Z hw inf ht⟩,inf,ht⟩

theoremₛ Successor.below (s : Successor Z ω μ κ) : M.mem μ κ :=
  (s.hartogs.2 _ s.inf.1.1).mpr (ZF.exists_inclusionInjection Z (pairs Z) (sub_id _))

theoremₛ Successor.le (s : Successor Z ω μ κ) (ik : M.mem i κ) :
    M.CardinalLessOrEqual (pairs Z) i μ := (s.hartogs.2 _ (s.base.ord.mem ik)).mp ik

theoremₛ Successor.width (s : Successor Z ω μ κ) (mi : M.mem μ i) (oi : M.IsOrdinal i)
    (small : Few_d (pairs Z) κ A) : M.CardinalLessOrEqual (pairs Z) A i := by
  obtain ⟨x,xk,e⟩ := small
  exact smaller Z (smaller Z e (s.le xk))
    (ZF.exists_inclusionInjection Z (pairs Z) (oi.transitive _ mi))

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Bound_d / boundPlus_m (ω μ i d) in M using I :=
  ⟪∃ c ∈ d, ∃ b ∈ c, ∃ a ∈ b, i ∈ a ∧ Formula.satisfies_isLimitOrdinal_iff(b) ∧
    ∃ A N, Layer_d(ω,a,A,N) ∧ ∃ f ∈ A, Formula.satisfies_isInjectionFromTo_iff(f,i,μ)⟫

theoremₛ bound_ex (H : M.Models ZFL) (s : Successor (lZF H) ω μ κ)
    (ik : M.mem i κ) (mi : M.mem μ i) :
    ∃ d, M.mem d κ ∧ Bound_d (pairs (lZF H)) ω μ i d := by
  let Z := lZF H
  let I := pairs Z
  have base := s.base
  obtain ⟨f,inj⟩ := s.le ik
  obtain ⟨γ,S,N,r,small,fs⟩ := reference_layer H base ik ((base.ord.mem ik).transitive _ mi)
    (fn0_of_function_l (ZF.modelsKP Z) inj.1)
  have gk := (small.sub (r.stage base.hw).2.2.2.sub).below base.reg.isCardinal r.ord
  obtain ⟨a,ak,ia,ga⟩ := higher Z base.lim ik gk
  have oa := base.ord.mem ak
  obtain ⟨A,L,l⟩ := layer_ex Z oa (fun x xw =>
    oa.transitive _ ga _ (r.1 _ xw))
  obtainₛ R, _rel, read := ⟪x, y ∈ κ | x ∈ y⟫ using I
  obtain ⟨C,club,pts⟩ := base.closure_points read (fun _ m => base.lim.2.2 _ m)
  obtain ⟨b,bc,ab⟩ := club.2 _ ak
  obtain ⟨bk,lim,_⟩ := pts _ bc
  obtain ⟨c,ck,bc⟩ := base.lim.2.2 _ bk
  obtain ⟨d,dk,cd⟩ := base.lim.2.2 _ ck
  exact ⟨d,dk,c,cd,b,bc,a,ab,ia,lim,A,L,l,f,(r.grows l base.hw ga).1 _ fs,inj⟩

theoremₛ pull_injection (vis : VisibleLayer Z ω U X γ V N Y)
    (ch : Chart Z ω U L X Q R j)
    (at' : M.TransitiveSet A) (av : M.mem A V) (map : Rd_entry_d A B j)
    (ka : M.mem κ A) (ma : M.mem μ A) (ki : Rd_entry_d κ i j) (mm : Rd_entry_d μ μ j)
    (fb : M.mem f B) (inj : M.IsSetInjectionFromTo (pairs Z) f i μ) :
    M.CardinalLessOrEqual (pairs Z) κ μ := by
  have bt := Transitions.transitive_image ch.iso ch.vt map at'
  have ib := (ch.mem ki map).mp ka
  have mb := (ch.mem mm map).mp ma
  let ha : Nonempty {x // M.mem x A} := ⟨⟨κ,ka⟩⟩
  let hb : Nonempty {x // M.mem x B} := ⟨⟨i,ib⟩⟩
  let ρ : Env (rt_model_l A ha) 2 :=
    (⟨fun _ => ⟨μ,ma⟩,fun _ => ⟨μ,ma⟩⟩ : Env (rt_model_l A ha) 1).push ⟨κ,ka⟩
  let η : Env (rt_model_l B hb) 2 :=
    (⟨fun _ => ⟨μ,mb⟩,fun _ => ⟨μ,mb⟩⟩ : Env (rt_model_l B hb) 1).push ⟨i,ib⟩
  let φ : Formula 1 2 := .existsE (Formula.isInjectionFromTo kpair_convention_l
    .newest (.bound 1) (.bound 2))
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]
  have t := vis.elementary ch.iso ch.vt map av at' ha hb φ closed ρ η (Fin.cases ki (fun _ => mm))
  simp only [φ,Formula.satisfies_exists_iff,
    rt_injection_formula_l at' ha Z.1 (KP.exists_pair (ZF.modelsKP Z)),
    rt_injection_formula_l bt hb Z.1 (KP.exists_pair (ZF.modelsKP Z)),
    Definitional.Term.eval_newest] at t
  obtain ⟨g,p⟩ := t.mpr ⟨⟨f,fb⟩,inj⟩
  exact ⟨g.val,p⟩

theoremₛ Bound_d.bounds (bd : Bound_d (pairs Z) ω μ i d)
    (s : Successor Z ω μ κ) (dk : M.mem d κ) (mi : M.mem μ i)
    (l : Layer_d (pairs Z) ω τ U L) (cl : Floor_d (pairs Z) ω U X)
    (ch : Chart Z ω U L X Q R j) (dst : Layer_d (pairs Z) ω η Q R)
    (ki : Rd_entry_d κ i j) (fix : FixedBy_d j i) : M.mem η d := by
  apply Classical.byContradiction
  intro no
  have od := s.base.ord.mem dk
  have dp : M.MemberSubset d Q := by
    have height := (dst.stage ch.hw).2.2.2
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) od dst.ord with eq|de|ed
    · exact eq.symm ▸ height.sub
    · exact sub_comp (dst.ord.transitive _ de) height.sub
    exact (no ed).elim
  obtain ⟨c,cd,b,bc,a,ab,ia,lim,A,N,t,f,fa,inj⟩ := bd
  have bq := dp _ (od.transitive _ cd _ bc)
  obtain ⟨γ,mc⟩ := ch.back (dp _ cd)
  obtain ⟨β,mb⟩ := ch.back bq
  obtain ⟨α,ma⟩ := ch.back (dp _ (od.transitive _ (od.transitive _ cd _ bc) _ ab))
  have gx := (ch.mem mb mc).mpr bc
  have ag := (ch.mem ma mb).mpr ab
  have ka := (ch.mem ki ma).mpr ia
  have xo := (ch.ord mc).mpr (od.mem cd)
  have go := xo.mem gx
  have bo := go.mem ag
  have wa := bo.transitive _ ka _ s.base.wk
  have wg := go.transitive _ ag _ wa
  have limit := limit_preimage ch.hw l cl ch xo (xo.transitive _ gx _ wg)
    (ch.src mc) gx wg mb lim
  obtain ⟨V,P,Y,ctx⟩ := visible_layer ch.hw l cl ch.sub (ch.src mb) wg limit
  obtain ⟨W,S,u⟩ := layer_ex Z bo (bo.transitive _ wa)
  have wx := index_carrier ch.hw l u cl (ch.src ma) (ch.sub _ (ch.src ma))
  obtain ⟨B,e⟩ := ch.map wx
  obtain ⟨T,v⟩ := indexed_layer_image ch u cl e ma
  have kw := (u.stage ch.hw).2.2.2.sub _ ka
  have mw := (u.tr ch.hw) _ kw _ s.below
  have fb := (t.unique v).1 ▸ fa
  exact s.hartogs.not_cardinalLessOrEqual (ZF.modelsKP Z)
    (pull_injection ctx ch (u.tr ch.hw) (u.mem ctx.layer ch.hw ag) e kw mw ki (fix _ mi) fb inj)

end InfinitaryCombinatorics.Jensen.DiamondPlus
