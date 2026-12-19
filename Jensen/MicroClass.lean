import MicroClosed

/-! # The union class of the levels

Collect ordinal indices, then take the ordinal part of a transitive
cover to get a single strict bound. This is ambient collection on an
actual formula and does not require a choice function for witnesses. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Found_d / found_m (ω x γ) in M using I :=
  ⟪∃ U L, Layer_d(ω,γ,U,L) ∧ x ∈ U⟫

set_predicate Inside_d / inside_m (x) in M using I :=
  ⟪∃ ω γ, Formula.satisfies_isOmega_iff(ω) ∧ Found_d(ω,x,γ)⟫
end

variable {Z : M.Models ZF}

theoremₛ Layer_d.inside (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω)
    (xu : M.mem x U) : Inside_d (pairs Z) x :=
  ⟨ω,γ,hw,U,L,l,xu⟩

theoremₛ Layer_d.marker (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω) :
    Inside_d (pairs Z) U := by
  obtain ⟨_,_,_,r,m,_⟩ := l.enclose hw
  exact r.inside hw m

theoremₛ Inside_d.atLevel (h : Inside_d (pairs Z) x) (hw : M.IsOmega ω) :
    ∃ γ U L, Layer_d (pairs Z) ω γ U L ∧ M.mem x U := by
  obtain ⟨w,γ,a,g⟩ := h
  obtain rfl := a.eq_l Z.1 hw
  exact ⟨γ,g⟩

theoremₛ Inside_d.transitive (h : Inside_d (pairs Z) x) (yx : M.mem y x) :
    Inside_d (pairs Z) y := by
  obtain ⟨_,_,a,_,_,l,v⟩ := h
  exact l.inside a (l.tr a x v _ yx)

theoremₛ inside_ordinal (Z : M.Models ZF) (o : M.IsOrdinal α) : Inside_d (pairs Z) α := by
  obtainₛ ω, hw := ⟪ωₛ[M]⟫
  obtain ⟨T,s⟩ := (show ∃ T, Pair_d M T ω α from by
    obtainₛ T, s := ⟪{ω,α}⟫
    exact ⟨T,s⟩)
  obtain ⟨B,tc⟩ := ZF.tc_exists_l (pairs Z) Z T
  obtain ⟨γ,g,r⟩ := KP.ordinal_part_l (ZF.modelsKP Z) tc.1
  have a := (r α).mpr ⟨tc.1 _ tc.2.1 _ ((s _).mpr (.inr rfl)),o⟩
  have w := (r ω).mpr ⟨tc.1 _ tc.2.1 _ ((s _).mpr (.inl rfl)),hw.isOrdinal (ZF.modelsKP Z)⟩
  obtain ⟨U,L,l⟩ := layer_ex Z g (g.transitive _ w)
  exact l.inside hw ((l.stage hw).2.2.2.sub _ a)

theoremₛ inside_bound (Z : M.Models ZF) (hw : M.IsOmega ω)
    (p : ∀ x, M.mem x X → Inside_d (pairs Z) x) :
    ∃ γ U L, Layer_d (pairs Z) ω γ U L ∧ M.MemberSubset X U := by
  let ρ : Env M 1 := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1)
  let φ : BinarySchema 1 := {
    code := closedₛ found_m
      (.bound 2) (.bound 1) .newest}
  have read x γ : φ.denote ρ x γ ↔ Found_d (pairs Z) ω x γ :=
    readₛ found_sat_l (pairs Z) Z.1 ..
  obtain ⟨B,b⟩ := ZF.collection_exists_d Z φ ρ X (fun x m => by
    obtain ⟨γ,g⟩ := (p x m).atLevel hw
    exact ⟨γ,(read x γ).mpr g⟩)
  obtainₛ D, u := ⟪B ∪ {ω}⟫
  obtain ⟨T,tc⟩ := ZF.tc_exists_l (pairs Z) Z D
  obtain ⟨δ,o,r⟩ := KP.ordinal_part_l (ZF.modelsKP Z) tc.1
  have wd := (r ω).mpr ⟨tc.1 _ tc.2.1 _ ((u _).mpr (.inr rfl)),hw.isOrdinal (ZF.modelsKP Z)⟩
  obtain ⟨V,N,v⟩ := layer_ex Z o (o.transitive _ wd)
  refine ⟨δ,V,N,v,fun x m => ?_⟩
  obtain ⟨γ,a,c⟩ := b x m
  obtain ⟨U,L,l,h⟩ := (read x γ).mp c
  have t := (r γ).mpr ⟨tc.1 _ tc.2.1 _ ((u _).mpr (.inl a)),l.ord⟩
  exact (l.grows v hw t).1 x h

theoremₛ inside_tuple (Z : M.Models ZF) (hw : M.IsOmega ω)
    {n : Nat} (p : Fin n → M.Domain) (h : ∀ i, Inside_d (pairs Z) (p i)) :
    ∃ γ U L, Layer_d (pairs Z) ω γ U L ∧ ∀ i, M.mem (p i) U := by
  induction n with
  | zero =>
    obtain ⟨U,L,l⟩ := layer_ex Z (hw.isOrdinal (ZF.modelsKP Z)) (sub_id _)
    exact ⟨ω,U,L,l,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨_,_,_,l,f⟩ := ih (fun i => p i.succ) fun i => h i.succ
    obtain ⟨_,_,_,r,a⟩ := (h 0).atLevel hw
    obtain ⟨ξ,X,R,s,_,b,c⟩ := l.join r hw
    exact ⟨ξ,X,R,s,Fin.cases (c _ a) (fun i => b _ (f i))⟩

theoremₛ inside_closed (Z : M.Models ZF) (op : Rd_sym) (a : Inside_d (pairs Z) x)
    (b : Inside_d (pairs Z) y) (c : Inside_d (pairs Z) z) (f : Rd_fun_d op x y z w) :
    Inside_d (pairs Z) w := by
  obtainₛ ω, hw := ⟪ωₛ[M]⟫
  let e : Fin 3 → M.Domain := Fin.cases x (Fin.cases y (fun _ => z))
  obtain ⟨_,_,_,l,h⟩ := inside_tuple Z hw e (Fin.cases a (Fin.cases b (fun _ => c)))
  obtain ⟨_,_,_,r,m,u⟩ := l.enclose hw
  have t := r.tr hw _ m
  exact r.inside hw (u op x y z (t _ (h 0)) (t _ (h 1)) (t _ (h 2)) _ f)

theoremₛ inside_sep (Z : M.Models ZF) {n} (φ : Delta0UnarySchema n)
    (ρ : Env M n) (hρ : ∀ i, Inside_d (pairs Z) (ρ.bound i)) (h : Inside_d (pairs Z) X) :
    ∃ Y, Inside_d (pairs Z) Y ∧ ∀ x, M.mem x Y ↔ M.mem x X ∧ φ.toUnarySchema.denote ρ x := by
  obtainₛ ω, hw := ⟪ωₛ[M]⟫
  obtain ⟨_,_,_,l,p⟩ := inside_tuple Z hw (ρ.push X).bound (Fin.cases h hρ)
  obtain ⟨_,_,_,r,m,u⟩ := l.enclose hw
  obtain ⟨Y,v,g⟩ := rd_separation_l (ZF.modelsKP Z) u (r.tr hw) m (l.tr hw) φ ρ
    (fun i => p i.succ) (X := X) (p 0)
  exact ⟨Y,r.inside hw v,g⟩


end InfinitaryCombinatorics.Jensen.Fine
