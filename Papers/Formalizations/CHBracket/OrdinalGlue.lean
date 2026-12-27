import Formalizations.CHBracket.OrdinalFiltration

/-!
# Projection of a splice

For a cut below the level of the spliced-in condition one just reads
that condition. At any later cut one splices it into the restricted tail.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}

namespace Filtration
variable (P : Filtration S) {i j p q r a b c x y : S.Domain}

theorem cut (v : P.Valid i) (h : P.Has p) : ∃ a, P.Cut i p a := by
  obtain ⟨a,t,_⟩ := P.lift v h
  exact ⟨a,t⟩

theorem extend (v : P.Valid i) (hp : P.Has p) (u : P.Cut i p a)
    (l : P.Level i q) (e : P.Le q a) : ∃ r, P.Meet p q r ∧ P.Cut i r q := by
  obtain ⟨b,g,h⟩ := P.lift v hp
  exact h _ l (P.unique u g ▸ e)

theorem mono (hp : P.Has p) (hq : P.Has q) (e : P.Le p q)
    (u : P.Cut i p a) (v : P.Cut i q b) : P.Le a b :=
  u.2.2 _ v.1.1 v.1 (P.trans hp hq v.1.1 e v.2.1)

theorem compose (v : P.Valid j) (s : i = j ∨ S.mem i j)
    (hp : P.Has p) (u : P.Cut j p a) (t : P.Cut i a b) : P.Cut i p b :=
  ⟨t.1,P.trans hp u.1.1 t.1.1 u.2.1 t.2.1,
    fun c m l e => t.2.2 c m l (u.2.2 c m (P.level_mono v s l) e)⟩

theorem past (v : P.Valid j) (s : i = j ∨ S.mem i j)
    (hp : P.Has p) (u : P.Cut j p a) (t : P.Cut i p b) : P.Cut i a b :=
  ⟨t.1,u.2.2 _ t.1.1 (P.level_mono v s t.1) t.2.1,
    fun c m l e => t.2.2 c m l (P.trans hp u.1.1 m u.2.1 e)⟩

theorem at_level (v : P.Valid i) (l : P.Level i p) (m : P.Level i q) (r' : P.Meet p q r) :
    P.Level i r := by
  obtain ⟨a,u⟩ := P.cut v r'.1
  have e := r'.2.2.2 a u.1.1 (u.2.2 _ l.1 l r'.2.1) (u.2.2 _ m.1 m r'.2.2.1)
  exact P.anti u.1.1 r'.1 e u.2.1 ▸ u.1

theorem cut_meet (v : P.Valid j) (hp : P.Has p) (l : P.Level j q)
    (r' : P.Meet p q r) (u : P.Cut j p a) (t : P.Cut j r b) : P.Meet a q b := by
  have ba := P.mono r'.1 hp r'.2.1 t u
  have bq := t.2.2 _ l.1 l r'.2.2.1
  refine ⟨t.1.1,ba,bq,fun x hx xa xq => ?_⟩
  obtain ⟨y,c⟩ := P.cut v hx
  have ya := c.2.2 _ u.1.1 u.1 xa
  have yq := c.2.2 _ l.1 l xq
  obtain ⟨z,g,s⟩ := P.extend v hp u c.1 ya
  have zq := P.trans g.1 c.1.1 l.1 g.2.2.1 yq
  have zr := r'.2.2.2 z g.1 g.2.1 zq
  exact P.trans hx c.1.1 t.1.1 c.2.1 (P.mono g.1 r'.1 zr s t)

theorem restrict_meet (v : P.Valid j) (hp : P.Has p) (l : P.Level j q)
    (r' : P.Meet p q r) (u : P.Cut j p a) (b' : P.Meet a q b) : P.Cut j r b := by
  obtain ⟨c,h⟩ := P.cut v r'.1
  exact P.meet_unique (P.cut_meet v hp l r' u h) b' ▸ h

end Filtration
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
