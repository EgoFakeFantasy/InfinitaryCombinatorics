import Sealing
import Martin

/-! In the constructible ground the sealed tree is ccc and has no branch.
Use precisely the tree sentence from the Martin-axiom extension. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen


section
variable (M : Structure.{u})

set_predicate Stops[M] / stops_m (F A x) in M :=
  ⟪∀ a ∈ A, Extends(F, a, x) → Formula.satisfies_extensionalEq_iff_eq(a, x)⟫

end

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {ω κ P E D F i r B : M.Domain}
include C

variable {V R H : M.Domain}

theorem asTree (hw : M.IsOmega ω) (hk : M.IsOrdinal κ) (hp : Earlier M ω κ P)
    (fn : M.IsSetFunction I F) (built : Built M ω E D F κ) :
    ∃ R H, Tree_d M κ P R H ∧
      (∀ x y, Entry_d M x y R ↔ M.mem x P ∧ M.mem y P ∧ Extends M F x y) ∧
      ∀ x j, Entry_d M x j H ↔ M.mem x P ∧ Lev M ω x j := by
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let φ : BinarySchema 1 := { code := closedₛ extends_m (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨R, _, rel⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ P
  have edge x y : Entry_d M x y R ↔ M.mem x P ∧ M.mem y P ∧ Extends M F x y :=
    (rel x y).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ extends_sat_l M C.1 ..)
  let σ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  let ψ : BinarySchema 1 := { code := closedₛ lev_m (.bound 2) (.bound 1) .newest }
  have sat x j : ψ.denote σ x j ↔ Lev M ω x j := readₛ lev_sat_l M C.1 ..
  obtain_dep ⟨H, heights, spec⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ σ
    (source := P) (target := κ)
    (fun x hx => ((hp x).mp hx).imp fun j h => (sat x j).mpr h.2)
    (fun x _ j k hj hk => levUnique ((sat x j).mp hj) ((sat x k).mp hk))
    (by
      intro x j hx hj
      obtain_dep ⟨k, hk, xk⟩ := (hp x).mp hx
      exact levUnique xk ((sat x j).mp hj) ▸ hk)
  have height x j : Entry_d M x j H ↔ M.mem x P ∧ Lev M ω x j :=
    (spec x j).trans (and_congr_right fun _ => sat x j)
  have past := past_of_built C hk hp fn built
  have order : Cond_order_d M P R P := {
    refl := fun x hx => (edge x x).mpr ⟨hx, hx, Or.inl rfl⟩
    trans := fun x y z hx hy hz xy yz => (edge x z).mpr ⟨hx, hz,
      past.trans x y z hx hy hz ((edge x y).mp xy).2.2 ((edge y z).mp yz).2.2⟩
    zero := fun x _ hx => False.elim (KP.mem_irrefl_d K P ((edge x P).mp hx).2.1) }
  refine ⟨R, H, ⟨order, ?_, ?_, ?_, ?_, ?_⟩, edge, height⟩
  · rintro x y hx hy ⟨t, tx, ty⟩
    exact (past.compare t x y tx.1 hx hy ((edge t x).mp tx.2.2).2.2
      ((edge t y).mp ty).2.2).imp (fun h => (edge x y).mpr ⟨hx, hy, h⟩)
        (fun h => (edge y x).mpr ⟨hy, hx, h⟩)
  · intro j hj
    obtain_dep ⟨e, _, he⟩ := hw.1.1
    obtain ⟨x, pair⟩ := I.total j e
    have xj : Lev M ω x j := ⟨e, he, pair⟩
    have hx := (hp x).mpr ⟨j, hj, xj⟩
    exact ⟨x, hx, (height x j).mpr ⟨hx, xj⟩⟩
  · exact fun x hx => heights.2.2 x hx
  · intro j hj k kj x hx xj
    obtain_dep ⟨_, a, _, pa, read⟩ := rowPath C fn built hj ((height x j).mp xj).2
    obtain_dep ⟨y, ya, yk⟩ := pa.2.1 k kj
    have hy := (hp y).mpr ⟨k, hk.transitive j hj k kj, yk⟩
    exact ⟨y, hy, (edge x y).mpr ⟨hx, hy, (read y).mpr (Or.inr ya)⟩,
      (height y k).mpr ⟨hy, yk⟩⟩
  · intro x hx y hy j hj k _ xy xj yk
    have xl := ((height x j).mp xj).2
    have yl := ((height y k).mp yk).2
    obtain_dep ⟨A, a, ha, pa, read⟩ := rowPath C fn built hj xl
    rcases (read y).mp ((edge x y).mp xy).2.2 with rfl | ya
    · exact Or.inr ⟨rfl, levUnique xl yl⟩
    obtain_dep ⟨l, lj, ly⟩ := (ha y).mp (pa.1 y ya)
    exact Or.inl (levUnique ly yl ▸ lj)


theorem sealedCCC (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
    (hp : Earlier M ω κ P) (code : M.IsSetInjectionFromTo I E P κ)
    (dia : DiamondSeq κ V D) (built : Built M ω E D F κ)
    (tree : Tree_d M κ P R H)
    (edge : ∀ x y, Entry_d M x y R ↔ M.mem x P ∧ M.mem y P ∧ Extends M F x y)
    (height : ∀ x j, Entry_d M x j H ↔ M.mem x P ∧ Lev M ω x j) :
    Ccc_d M I ω P R P := by
  classical
  intro A anti
  let ρ : Env M 2 := ⟨fun j => [F,A].get j, fun _ => F⟩
  let φ : UnarySchema 2 := {code := closedₛ stops_m (.bound 1) (.bound 2) .newest}
  obtain ⟨U, mem⟩ := ZF.separation_exists_d Z φ ρ P
  have stops x : M.mem x U ↔ M.mem x P ∧ Stops M F A x :=
    (mem x).trans (and_congr_right fun _ => readₛ stops_sat_l M C.1 ..)
  have dense : Dense M P F U := by
    refine ⟨fun x hx => ((stops x).mp hx).1, fun x hx => ?_⟩
    by_cases h : ∃ a, M.mem a A ∧ Extends M F a x
    · obtain_dep ⟨a, ha, ax⟩ := h
      refine ⟨a, (stops a).mpr ⟨(anti.1 a ha).1, fun b hb ba => ?_⟩, ax⟩
      have bp := (anti.1 b hb).1
      exact anti.2 b a hb ha ⟨b, below_refl_l tree.1 bp (anti.1 b hb).2,
        (edge b a).mpr ⟨bp, (anti.1 a ha).1, ba⟩⟩
    · exact ⟨x, (stops x).mpr ⟨hx, fun a ha ax => False.elim (h ⟨a, ha, ax⟩)⟩, Or.inl rfl⟩
  obtain_dep ⟨i, hi, meet⟩ := sealDense C hw hk hp code dia built dense
  obtain ⟨B, hb⟩ := ZF.exists_cartesianProduct Z I i ω
  have sub : M.MemberSubset A B := by
    intro a ha
    have ap := (anti.1 a ha).1
    obtain_dep ⟨j, hj, aj⟩ := (hp a).mp ap
    have bound x (xp : M.mem x P) (xi : Lev M ω x i) (ax : Entry_d M a x R) : M.mem a B := by
      obtain_dep ⟨y, hy, xy, low⟩ := meet x xi
      have py := dense.1 y hy
      have ay := tree.1.trans a x y ap xp py ax ((edge x y).mpr ⟨xp, py, xy⟩)
      have eq := ((stops y).mp hy).2 a ha ((edge a y).mp ay).2.2
      subst y
      exact (hb a).mpr low
    rcases hk.1.wellOrder.linear.compare j hj i hi with eq | ji | ij
    · have := C.1.eq_of_same_members j i eq
      subst j
      exact bound a ap aj (tree.1.refl a ap)
    · exact (hb a).mpr ⟨j, ji, aj⟩
    · obtain_dep ⟨x, xp, ax, xi⟩ := tree.2.2.2.2.1 j hj i ij a ap ((height a j).mpr ⟨ap, aj⟩)
      exact bound x xp ((height x i).mp xi).2 ax
  obtain ⟨g, hg⟩ := ZF.exists_identityBijection Z I ω
  obtain ⟨f, hf⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨u, hu⟩ := ZF.countable_product_l I Z hw ((hk.2 i (hk.1.mem hi)).mp hi) ⟨g, hg.1⟩ hb
  exact ZF.exists_compositionInjection Z I hf hu

section
variable (N : Structure.{u})
set_predicate Off[N] / off_m (F A x) in N :=
  ⟪∀ a ∈ A, ¬ Extends(F, a, x)⟫
end

theorem sealedNoBranch (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
    (hp : Earlier M ω κ P) (code : M.IsSetInjectionFromTo I E P κ)
    (dia : DiamondSeq κ V D) (built : Built M ω E D F κ)
    (tree : Tree_d M κ P R H)
    (edge : ∀ x y, Entry_d M x y R ↔ M.mem x P ∧ M.mem y P ∧ Extends M F x y)
    (height : ∀ x j, Entry_d M x j H ↔ M.mem x P ∧ Lev M ω x j) :
    ¬ ∃ A, Branch_d M κ P R H A := by
  classical
  rintro ⟨A, br⟩
  let ρ : Env M 2 := ⟨fun j => [F,A].get j, fun _ => F⟩
  let φ : UnarySchema 2 := {code := closedₛ off_m (.bound 1) (.bound 2) .newest}
  obtain ⟨U, mem⟩ := ZF.separation_exists_d Z φ ρ P
  have off x : M.mem x U ↔ M.mem x P ∧ Off M F A x :=
    (mem x).trans (and_congr_right fun _ => readₛ off_sat_l M C.1 ..)
  have dense : Dense M P F U := by
    refine ⟨fun x hx => ((off x).mp hx).1, fun p hp' => ?_⟩
    obtain_dep ⟨j, hj, pj⟩ := (hp p).mp hp'
    obtain ⟨g, hg⟩ := ZF.exists_identityBijection Z I ω
    have lim := (ZFC.hartogs_regular_l I C hw ⟨ZF.omega_cardinal_l I Z hw, g, hg.1⟩ hk).isLimitOrdinal
    obtain_dep ⟨k, hk', jk⟩ := lim.2.2 j hj
    obtain_dep ⟨r, B, kr, hb, rule⟩ := built k hk'
    obtain_dep ⟨m, hm, n, hn, ne, a, b, ma, nb, pa, pb⟩ := rule.2 p ((hb p).mpr ⟨j, jk, pj⟩)
    obtain ⟨x, xm⟩ := I.total k m
    obtain ⟨y, yn⟩ := I.total k n
    have hx := (hp x).mpr ⟨k, hk', m, hm, xm⟩
    have hy := (hp y).mpr ⟨k, hk', n, hn, yn⟩
    have xk := (height x k).mpr ⟨hx, m, hm, xm⟩
    have yk := (height y k).mpr ⟨hy, n, hn, yn⟩
    by_cases h : Off M F A x
    · exact ⟨x, (off x).mpr ⟨hx, h⟩, Or.inr ⟨k, m, r, a, xm, kr, ma, pa⟩⟩
    refine ⟨y, (off y).mpr ⟨hy, ?_⟩, Or.inr ⟨k, n, r, b, yn, kr, nb, pb⟩⟩
    intro v hv vy
    apply h
    intro u hu ux
    have up := br.1 u hu
    have vp := br.1 v hv
    have ur := (edge u x).mpr ⟨up, hx, ux⟩
    have vr := (edge v y).mpr ⟨vp, hy, vy⟩
    have cmp : Cmp_d M P R P x y := by
      rcases br.2.1 u hu v hv with uv | vu
      · exact ⟨u, ⟨up, ne_of_mem C up, ur⟩, tree.1.trans u v y up vp hy uv vr⟩
      · exact ⟨v, ⟨vp, ne_of_mem C vp, tree.1.trans v u x vp up hx vu ur⟩, vr⟩
    have eq : x = y := by
      rcases tree.2.1 x y hx hy cmp with xy | yx
      · exact (tree.2.2.2.2.2 x hx y hy k hk' k hk' xy xk yk).elim
          (fun lt => False.elim (KP.mem_irrefl_d K k lt)) And.left
      · exact (tree.2.2.2.2.2 y hy x hx k hk' k hk' yx yk xk).elim
          (fun lt => False.elim (KP.mem_irrefl_d K k lt)) (fun h => h.1.symm)
    subst y
    exact ne (kpair_injective_l M xm yn).2
  obtain_dep ⟨i, hi, meet⟩ := sealDense C hw hk hp code dia built dense
  obtain_dep ⟨x, hx, xi⟩ := br.2.2 i hi
  obtain_dep ⟨y, hy, xy, _⟩ := meet x ((height x i).mp xi).2
  exact ((off y).mp hy).2 x hx xy


theorem negSH_of_diamond (d : M.SatisfiesSentence diamondSentence) :
    M.SatisfiesSentence negSH := by
  intro free
  let ρ : Env M 0 := ⟨Fin.elim0, free⟩
  obtain_dep ⟨w, k, V, D, hw, hk, _, dia⟩ := (diamond_sat Z ρ).mp (d free)
  apply (Formula.satisfies_neg_iff ρ (sh_m kpair_convention_l)).mpr
  intro yes
  obtain_dep ⟨w', k', hw', hk', branch⟩ := (sh_sat_l I C.1 ρ).mp yes
  have eq := C.1.eq_of_same_members w' w (fun x =>
    ⟨hw'.2 w hw.1 x, hw.2 w' hw'.1 x⟩)
  subst w'
  have eq := C.1.eq_of_same_members k' k (fun x =>
    ⟨fun h => (hk.2 x (hk'.1.mem h)).mpr ((hk'.2 x (hk'.1.mem h)).mp h),
      fun h => (hk'.2 x (hk.1.mem h)).mpr ((hk.2 x (hk.1.mem h)).mp h)⟩)
  subst k'
  obtain ⟨id, iw⟩ := ZF.exists_identityBijection Z I w
  have wk := (hk.2 w (ZF.omega_cardinal_l I Z hw).1).mpr ⟨id, iw.1⟩
  have inc := ZF.exists_inclusionInjection Z I (hk.1.transitive.memberSubset wk)
  obtain ⟨P, hp⟩ := ZF.exists_cartesianProduct Z I k w
  obtain ⟨idk, ik⟩ := ZF.exists_identityBijection Z I k
  obtain ⟨e, code⟩ := ZF.infinite_product_l I Z hw ⟨hk.isCardinal Z I, inc⟩ ⟨idk, ik.1⟩ inc hp
  have levels : Earlier M w k P := hp
  obtain_dep ⟨F, fn, built⟩ := build C hw hk levels e D
  obtain_dep ⟨R, H, tree, edge, height⟩ := asTree C hw hk.1 levels fn built
  have ccc := sealedCCC C hw hk levels code dia built tree edge height
  exact sealedNoBranch C hw hk levels code dia built tree edge height (branch P R H tree ccc)

end InfinitaryCombinatorics.Suslin
