import SlalomPadding

/-! Pure decisions for finite-alphabet names. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

section
variable (M : Structure.{u})

/-- A mark need only be dense below p. Requiring a mark on p itself
would depend on how the name table was presented. -/
set_predicate Decides_d / decides_m (D V H i x p) in M :=
  ⟪∀ q ∈ D, entry_sat_l(q,p,V) → ∃ r ∈ D, entry_sat_l(r,q,V) ∧
    Bounding.mark_sat_l(H,i,x,r)⟫

set_predicate Omits_d / omits_m (D V H i x p) in M :=
  ⟪∀ q ∈ D, entry_sat_l(q,p,V) → ¬ Bounding.mark_sat_l(H,i,x,q)⟫

private set_predicate Excludes_d / excludes_m (D V H C p i k) in M :=
  ⟪∃ q ∈ C, entry_sat_l(q,p,V) ∧ ∀ x ∈ k, Omits_d(D,V,H,i,x,q)⟫

set_predicate Reads_d / reads_m (D V H d p) in M :=
  ⟪∀ i ∈ d, ∃ x, Decides_d(D,V,H,i,x,p)⟫

private set_predicate Ready_d / ready_m (D V H C p d) in M :=
  ⟪∃ q ∈ C, entry_sat_l(q,p,V) ∧ Reads_d(D,V,H,d,q)⟫
end

/-- C consists of conditions with the fixed stem. -/
structure PureChoice (M : Structure.{u}) (D V H C : M.Domain) : Prop where
  sub : M.MemberSubset C D
  decide : ∀ p, M.mem p C → ∀ i x, ∃ q, M.mem q C ∧ Entry_d M q p V ∧
    (Decides_d M D V H i x q ∨ Omits_d M D V H i x q)

/-- A finite alphabet turns binary pure decision into a decision of
the actual digit. The induction runs over the internal naturals. -/
theoremₛ pure_letter (hw : M.IsOmega w) (tab : Bounding.Table M w D V H)
    (valid : Valid M a H) (fa : Positive_d pairs w a) (pure : PureChoice M D V H C)
    (hp : M.mem p C) (hi : M.mem i w) :
    ∃ q, M.mem q C ∧ Entry_d M q p V ∧ ∃ x, Decides_d M D V H i x q := by
  apply Classical.byContradiction
  intro no
  have excluded : ∀ k, M.mem k w → Excludes_d M D V H C p i k := by
    apply hw.induction (Excludes_d M D V H C p i)
    · obtainₛ X,law := ⟪k ∈ w | excludes_sat_l(D,V,H,C,p,i,k)⟫
      exact ⟨X,law⟩
    · exact fun _ empty => ⟨p,hp,tab.refl p (pure.sub p hp),fun _ hx => (empty _ hx).elim⟩
    rintro k _ ⟨q,hq,qp,old⟩ l sk
    obtain_dep ⟨r,hr,rq,now⟩ := pure.decide q hq i k
    have rp := tab.trans r q p (pure.sub r hr) (pure.sub q hq) (pure.sub p hp) rq qp
    refine ⟨r,hr,rp,?_⟩
    intro x hx
    rcases (sk x).mp hx with lt | eq
    · exact fun t ht tr => old x lt t ht
        (tab.trans t r q ht (pure.sub r hr) (pure.sub q hq) tr rq)
    have same := Z.1.eq_of_same_members x k eq
    subst x
    exact now.elim (fun yes => (no ⟨r,hr,rp,k,yes⟩).elim) id
  obtain_dep ⟨m,hm,im⟩ := fa.1.2.2 i hi
  obtain_dep ⟨q,hq,_,avoid⟩ := excluded m hm
  obtain_dep ⟨r,hr,rq,x,_,hit⟩ := tab.total q (pure.sub q hq) i hi
  exact avoid x (valid r i x hit m im) r hr rq hit

theorem reads_down (tab : Bounding.Table M w D V H) (hp : M.mem p D) (hq : M.mem q D)
    (qp : Entry_d M q p V) (yes : Reads_d M D V H d p) : Reads_d M D V H d q := by
  intro i hi
  obtain ⟨x,dec⟩ := yes i hi
  exact ⟨x,fun r hr rq => dec r hr (tab.trans r q p hr hq hp rq qp)⟩

/-- Block pure decision keeps the fixed stem independent of the
number of digits requested. -/
theoremₛ pure_block (hw : M.IsOmega w) (tab : Bounding.Table M w D V H)
    (valid : Valid M a H) (fa : Positive_d pairs w a) (pure : PureChoice M D V H C)
    (hp : M.mem p C) :
    ∀ d, M.mem d w → ∃ q, M.mem q C ∧ Entry_d M q p V ∧ Reads_d M D V H d q := by
  apply hw.induction (Ready_d M D V H C p)
  · obtainₛ X,law := ⟪d ∈ w | ready_sat_l(D,V,H,C,p,d)⟫
    exact ⟨X,law⟩
  · exact fun _ empty => ⟨p,hp,tab.refl p (pure.sub p hp),fun _ hx => (empty _ hx).elim⟩
  rintro i hi ⟨q,hq,qp,old⟩ j ij
  obtain_dep ⟨r,hr,rq,x,read⟩ := pure_letter Z hw tab valid fa pure hq hi
  refine ⟨r,hr,tab.trans r q p (pure.sub r hr) (pure.sub q hq) (pure.sub p hp) rq qp,?_⟩
  intro k hk
  rcases (ij k).mp hk with lt | eq
  · exact reads_down tab (pure.sub q hq) (pure.sub r hr) rq old k lt
  exact (Z.1.eq_of_same_members k i eq).symm ▸ (show ∃ x, Decides_d M D V H i x r from ⟨x,read⟩)

end Narrow

end InfinitaryCombinatorics.CountableSupport
