import VerticalUniform

/-! The vertical name theorem, both in the kernel and in actual generic extensions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Reading_d / reading_m () in M using I, hE :=
  ⟪∀ w b δ X L S F G Y θ, Formula.satisfies_isOmega_iff(w) → Grid_d(w,b,δ,X,L) →
    Cell_d(L,S,F,G) → Cover_d(S,X,Y) → Active_d(δ,b,Y,L) →
    Formula.satisfies_isOrdinal_iff(θ) → Directed_d(θ,Y) →
    ∀ i D V, entry_sat_l(i,D,F) → entry_sat_l(i,V,G) → ChainAt_d(θ,D,V) →
      ∀ N f, Short_d(θ,N) → name_sat_l(D,f) → Reader_d(Y,L,i,b,D,V,f,N)⟫

noncomputable def reading : Sentence := ⟨reading_m,reading_m_freeClosed⟩

/-- Uniform vertical reading in object ZFC. The chain bound is
needed only for the actual column in question. The domain can be
any ground set of size below θ. -/
theoremₛ derives_reading : Derives ZFC reading := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  apply (reading_sat_l I C.1 η).mpr
  intro w b δ X L S F G Y θ hw mat c cv live ot dir i D V hd hv cc A f short nf
  have sys := ((mat.2.2.1 S F G).mp c).2.1
  have dense := direct C mat c cv hw live ((sys.conditions.2.2 i).mpr ⟨D,hd⟩)
  exact uniform_forces C mat c cv hd hv dense nf enum onto ot dir cc short

/-- A member of the union of the intermediate extensions.
Membership is by actual evaluation of a lower-row name. -/
noncomputable def Appears (M : Structure.{u}) (Y L i D V : M.Domain)
    (Ω : M.Domain → Prop) (x : Name_quot_l M D V D Ω) : Prop :=
  ∃ U, M.mem U Y ∧ ∃ H K B R s, Cell_d M L U H K ∧ Entry_d M i B H ∧ Entry_d M i R K ∧
    Name_d M B s ∧ Qval_d M D V D Ω s x

variable (mat : Grid_d pairs w b δ X L) (crown : Cell_d M L S F G) (cover : Cover_d M S X Y)
include mat crown cover
variable (hd : ent i D F) (hv : ent i V G)
include hd hv

/-- The definition agrees with membership in an actual
intermediate model under its canonical prefix embedding. -/
theoremₛ appears_iff (gen : Generic_d M D V D Ω) (x : (large).Domain) :
    Appears M Y L i D V Ω x ↔
    ∃ U, M.mem U Y ∧ ∃ H K B R, Cell_d M L U H K ∧ ent i B H ∧ ent i R K ∧
      ∃ ι, PrefixMap Z B R D V Ω ι ∧ ∃ y, ι y = x := by
  constructor
  · rintro ⟨U,hu,H,K,B,R,s,cell,hb,hr,ns,vx⟩
    have sys := ((mat.2.2.1 U H K).mp cell).2.1
    have lo := sys.stages i B R hb hr
    have hi := ((mat.2.2.1 S F G).mp crown).2.1.stages i D V hd hv
    have sub := mat.2.2.2 U S H K F G cell crown (cover.2.2.1 U hu)
      i ((sys.conditions.2.2 i).mpr ⟨B,hb⟩) B R D V hb hr hd hv
    obtain_dep ⟨ι,inc⟩ := model Z lo.order hi.order sub gen
    obtain_dep ⟨y,vy⟩ := name_value_l (R := R) (z := B) (U := cut) ns
    exact ⟨U,hu,H,K,B,R,cell,hb,hr,ι,inc,y,qval_unique_l (inc.names _ _ vy) vx⟩
  rintro ⟨U,hu,H,K,B,R,cell,hb,hr,ι,inc,y,rfl⟩
  obtain_dep ⟨s,ns,vy⟩ := value_name_l (M := M) (B := B) (R := R) (z := B) (U := cut) y
  exact ⟨U,hu,H,K,B,R,s,cell,hb,hr,ns,inc.names _ _ vy⟩

/-- The extension form of the theorem, also for arbitrary
externally uncountable ground models. Values can start in
different rows, without an internal enumeration of those rows. -/
theoremₛ appears_function (hw : M.IsOmega w) (active : Active_d M δ b Y L)
    (ot : ord θ) (dir : Directed_d pairs θ Y) (cc : ChainAt_d pairs θ D V) (size : Short_d pairs θ N)
    (gen : Generic_d M D V D Ω) (C : (large).Models ZFC)
    (e : M.Domain → (large).Domain) (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y)
    (g : (large).Domain)
    (fn : (large).IsSetFunction (kpair_interpretation_l (large) C.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))) g)
    (dom : (large).IsDomainOf (kpair_interpretation_l (large) C.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))) (e N) g)
    (each : ∀ x y, Entry_d (large) x y g → Appears M Y L i D V Ω y) :
    Appears M Y L i D V Ω g := by
  have sys := ((mat.2.2.1 S F G).mp crown).2.1
  have hi := sys.stages i D V hd hv
  have id' := (sys.conditions.2.2 i).mpr ⟨D,hd⟩
  have dense := direct Z mat crown cover hw active id'
  obtain_dep ⟨f,nf,vf⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := Ω) g
  obtain_dep ⟨U,hu,H,K,B,R,r,cell,hb,hr,table,rep⟩ :=
    uniform_copy Z mat crown cover hd hv ot dir cc size (f := f)
  have lo := ((mat.2.2.1 U H K).mp cell).2.1.stages i B R hb hr
  have sub := mat.2.2.2 _ _ _ _ _ _ cell crown (cover.2.2.1 U hu) i id' B R D V hb hr hd hv
  obtain_dep ⟨ι,inc⟩ := model Z lo.order hi.order sub gen
  refine ⟨U,hu,H,K,B,R,r,cell,hb,hr,table.1,copy_value Z lo hi gen inc chk vf sub full fn dom table ?_⟩
  intro n hn
  obtain_dep ⟨y,ny⟩ := (dom (e n)).mp ((full N _).mpr ⟨n,hn,rfl⟩)
  obtain_dep ⟨W,hW,J,P,E,I,s,c,he,hj,ns,vy⟩ := each _ _ ny
  obtain_dep ⟨a,ca,_⟩ := zf_check_l M zf hi.base n
  obtain_dep ⟨p,gp,force⟩ := (rel_force_truth_l hi.order zf gen (chk _ _ ca) vy vf).mpr ny
  have h : Access_d M Y L i b D V f n p := ⟨W,hW,J,P,E,I,s,c,he,hj,ns,a,ca,force⟩
  obtain_dep ⟨q,gq,vote⟩ := vote_in_filter Z mat crown cover hd hv dense nf gen (rep n hn) gp h
  exact ⟨q,gq,vote_at Z mat vote (fun _ h => h) cell hb hr⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
