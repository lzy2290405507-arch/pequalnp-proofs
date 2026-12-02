import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124005__k12.Grid

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 25
def CELL_FULL : ℕ := 33554431
def TARGET_FULL : ℕ := 23776751

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

def inputWord (tt lo hi a b : Nat) : W :=
  let split := lo ^^^ hi
  ⟨tt, lo, hi, lo &&& split, split, a, b, a ||| b⟩

structure Job where
  mask : Nat
  target : Nat
  pairMask : Nat
  guard : Nat
  initial : Nat
  budget : Nat
  minors : List (Nat × Nat)
  inputs : List W

def Job.roots (j : Job) : List St :=
  (j.inputs.sublists.filter (okRoot j.pairMask j.guard j.initial j.budget)).map
    (fun l => ⟨0, Nat.sub j.initial (sumC l), l⟩)

def Job.closed (j : Job) (s : St) : Bool :=
  !noptF j.mask j.target (j.mask ^^^ j.target) j.pairMask j.guard j.budget s.ls s.pz s.ws

def exchangeWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ (2^i ||| 2^j)

def exchangeIndex (i j k : Nat) : Nat := if k = i then j else if k = j then i else k

theorem exchangeBit (i j w k : Nat) :
    (exchangeWord i j w).testBit k = w.testBit (exchangeIndex i j k) := by
  by_cases e : i = j
  · subst j
    by_cases h : k = i <;> simp [exchangeWord, exchangeIndex, h]
  · by_cases a : k = i
    · subst k
      cases h : w.testBit i <;> cases q : w.testBit j <;>
        simp [exchangeWord, exchangeIndex, e, Ne.symm e, h, q, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
    · by_cases b : k = j
      · subst k
        cases h : w.testBit i <;> cases q : w.testBit j <;>
          simp [exchangeWord, exchangeIndex, e, Ne.symm e, h, q, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
      · by_cases t : w.testBit i = w.testBit j <;>
          simp [exchangeWord, exchangeIndex, a, b, Ne.symm a, Ne.symm b, t, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]

theorem exchangeTwice (i j w : Nat) : exchangeWord i j (exchangeWord i j w) = w := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [exchangeBit, exchangeBit]
  by_cases a : k = i
  · subst k
    by_cases b : i = j <;> simp [exchangeIndex, b, eq_comm]
  · by_cases b : k = j
    · subst k
      simp [exchangeIndex, a]
    · simp [exchangeIndex, a, b]

structure WordAction where
  run : Nat → Nat
  inj : Function.Injective run
  zero : run 0 = 0
  band : ∀ a b, run (a &&& b) = run a &&& run b
  bor : ∀ a b, run (a ||| b) = run a ||| run b
  bxor : ∀ a b, run (a ^^^ b) = run a ^^^ run b

def exchangeAction (i j : Nat) : WordAction where
  run := exchangeWord i j
  inj := fun {a b} h => by simpa only [exchangeTwice] using congrArg (exchangeWord i j) h
  zero := by simp [exchangeWord]
  band := fun a b => by apply Nat.eq_of_testBit_eq; intro k; simp only [exchangeBit, Nat.testBit_and]
  bor := fun a b => by apply Nat.eq_of_testBit_eq; intro k; simp only [exchangeBit, Nat.testBit_or]
  bxor := fun a b => by apply Nat.eq_of_testBit_eq; intro k; simp only [exchangeBit, Nat.testBit_xor]

def seqAction (qs : List (Nat × Nat)) : WordAction :=
  match qs with
  | [] => ⟨id, fun {_ _} h => h, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | (i,j)::xs =>
    let a := exchangeAction i j
    let b := seqAction xs
    ⟨fun w => b.run (a.run w), b.inj.comp a.inj, by rw [a.zero,b.zero],
      fun u v => by rw [a.band,b.band], fun u v => by rw [a.bor,b.bor],
      fun u v => by rw [a.bxor,b.bxor]⟩

theorem actionBuild (f : WordAction) (M t : Nat) {k : Nat} {av : Finset Nat}
    (h : build (bopM M) (uopM M) t k av) :
    build (bopM (f.run M)) (uopM (f.run M)) (f.run t) k (av.image f.run) := by
  induction k generalizing av with
  | zero => exact Finset.mem_image_of_mem _ h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · refine Or.inr (Or.inl ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb, fun e => hab (f.inj e), f.run z, ?_, ?_⟩)
      · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        obtain ⟨op, hz0, hzM⟩ := hz
        refine ⟨?_, fun e => hz0 (f.inj (e.trans f.zero.symm)), fun e => hzM (f.inj e)⟩
        rcases op with e | e
        · exact Or.inl ((congrArg f.run e).trans (f.band a b))
        · exact Or.inr ((congrArg f.run e).trans (f.bor a b))
      · simpa only [Finset.image_insert] using ih tail
    · refine Or.inr (Or.inr ⟨_, Finset.mem_image_of_mem _ ha, f.run z, ?_, ?_⟩)
      · simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
        obtain ⟨op,hz0,hzM⟩ := hz
        exact ⟨(congrArg f.run op).trans (f.bxor M a), fun e => hz0 (f.inj (e.trans f.zero.symm)), fun e => hzM (f.inj e)⟩
      · simpa only [Finset.image_insert] using ih tail

namespace Restricted
section
variable (bank : List Nat)
def avM (M : ℕ) : Finset ℕ := (bank.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM bank M)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 11 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (20 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  bank.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (bank.map (fun x => Nat.land x M)).contains w.tt)

def covered (M : Nat) (bans : List (List Nat)) (ws : List W) : Bool :=
  bans.any (fun b => ws.all (fun w => decide (w.tt ∈ avM b M)))

theorem prove_with (bans : List (List Nat)) {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode bank M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute bank p.1 (p.2 - 1))
    (hBan : ∀ b ∈ bans, SubRefute b M K)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => covered M bans s.ws || !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute bank M K := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK11⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM bank p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 20 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (avM bank) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avM bank (lanes.getD idx (0, 0)).1, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  by_cases lifted : covered M bans l = true
  · obtain ⟨b, hb, hl⟩ := List.any_eq_true.mp lifted
    have subset : (l.map W.tt).toFinset ⊆ avM b M := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact of_decide_eq_true (List.all_eq_true.mp hl w hw)
    have built := build_mono (build_subset (liveTrace_to_build htr') subset) hzs_le
    rw [ht_eq] at built
    exact (hBan b hb) built
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change covered M bans l || !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  have un : covered M bans l = false := Bool.eq_false_iff.mpr lifted
  simp only [un, Bool.false_or] at h2
  rw [h1] at h2; exact Bool.noConfusion h2

def closeWith (j : Job) (bans : List (List Nat)) (s : St) : Bool :=
  covered j.mask bans s.ws || j.closed s

theorem jobWith (j : Job) (bans : List (List Nat))
    (ready : checkNode bank j.mask j.target (j.mask ^^^ j.target) j.pairMask j.guard j.initial j.budget j.minors j.inputs = true)
    (lower : ∀ p ∈ j.minors, SubRefute bank p.1 (p.2 - 1))
    (known : ∀ b ∈ bans, SubRefute b j.mask j.budget)
    (closed : j.roots.all (closeWith j bans) = true) : SubRefute bank j.mask j.budget :=
  prove_with bank bans ready lower known closed

theorem smaller {M k n : Nat} (h : SubRefute bank M n) (le : k ≤ n) : SubRefute bank M k :=
  fun e => h (build_mono e le)

theorem equivalent (oldBank : List Nat) {M R k : Nat} (moves : List (Nat × Nat)) (old : SubRefute oldBank R k)
    (hm : (seqAction moves).run M = R)
    (ht : (seqAction moves).run (TARGET_FULL &&& M) = TARGET_FULL &&& R)
    (hs : (avM bank M).image (seqAction moves).run = avM oldBank R) : SubRefute bank M k := by
  intro h
  apply old
  simpa only [hm,ht,hs] using actionBuild (seqAction moves) M (TARGET_FULL &&& M) h

end
end Restricted

def moveList (word : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (word % 32, (word / 32) % 32) :: moveList (word / 1024) n

theorem transportWord {b c : List Nat} {M R k : Nat} (old : Restricted.SubRefute c R k) (word n : Nat)
    (checked : let f := (seqAction (moveList word n)).run
               decide (f M = R) && decide (f (TARGET_FULL &&& M) = TARGET_FULL &&& R) &&
                 decide ((Restricted.avM b M).image f = Restricted.avM c R) = true) :
    Restricted.SubRefute b M k := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
  exact Restricted.equivalent b c (moveList word n) old checked.1.1 checked.1.2 checked.2

end CircP
end PEqualNP.Outside.V_meta_124005__k12.Grid

namespace PEqualNP.Outside.V_meta_124005__k12.Grid
def stock509 : List Nat := [31,31744,1015808,32505856,1082401,2164802,4329604,8659208]
def stock765 : List Nat := [31,31744,1015808,32505856,1082401,2164802,4329604,17318416]
def stock893 : List Nat := [31,31744,1015808,32505856,1082401,2164802,8659208,17318416]
def stock957 : List Nat := [31,31744,1015808,32505856,1082401,4329604,8659208,17318416]
def stock989 : List Nat := [31,31744,1015808,32505856,2164802,4329604,8659208,17318416]
def stock1005 : List Nat := [31,31744,1015808,1082401,2164802,4329604,8659208,17318416]
def stock1013 : List Nat := [31,31744,32505856,1082401,2164802,4329604,8659208,17318416]
def stock1017 : List Nat := [31,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def stock1020 : List Nat := [31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def stock1023 : List Nat := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

structure Y (b : List Nat) where
  m : Nat
  k : Nat
  sound : Restricted.SubRefute b m k
private abbrev y {b m k} (h : Restricted.SubRefute b m k) : Y b := ⟨m,k,h⟩
private def xy {b : List Nat} (l : List (Y b)) := l.map fun x => (x.m,x.k+1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem xySound {b : List Nat} (l : List (Y b)) (p) (hp : p ∈ xy l) : Restricted.SubRefute b p.1 (p.2-1) := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
  exact x.sound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem mov (b : List Nat) (M : Nat) {c : List Nat} {R k : Nat}
    (old : Restricted.SubRefute c R k) (w n : Nat)
    (h : let f := (seqAction (moveList w n)).run
         decide (f M = R) && decide (f (TARGET_FULL &&& M) = TARGET_FULL &&& R) &&
         decide ((Restricted.avM b M).image f = Restricted.avM c R) = true := by decide +kernel) :
    Restricted.SubRefute b M k := transportWord old w n h
private abbrev iw := inputWord
private abbrev ew (t l h : Nat) := inputWord t l h 0 0
private def job0 (M bits K : Nat) (ws : List W) : Job :=
  ⟨M, TARGET_FULL &&& M, bits, 0, 0, K, [], ws⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem close0 (b : List Nat) (j : Job)
    (ready : Restricted.checkNode b j.mask j.target (j.mask ^^^ j.target) j.pairMask j.guard j.initial j.budget j.minors j.inputs = true := by decide +kernel)
    (empty : j.minors = [] := by rfl)
    (done : j.roots.all (Restricted.closeWith j []) = true := by decide +kernel) :
    Restricted.SubRefute b j.mask j.budget := by
  apply Restricted.jobWith b j [] ready _ ball_nil done
  rw [empty]
  exact ball_nil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := ball_cons ha hl
private abbrev s0 := stock509
private abbrev s1 := stock765
private abbrev s2 := stock893
private abbrev s3 := stock957
private abbrev s4 := stock989
private abbrev s5 := stock1005
private abbrev s6 := stock1013
private abbrev s7 := stock1017
private abbrev s8 := stock1020
private abbrev s9 := stock1023
private abbrev a0 := 33553439
private abbrev a1 := 0xf781e
private abbrev a2 := 0xffc1f
private abbrev a3 := 32537631
private abbrev a4 := 33521695
private abbrev a7 := 20545555
private abbrev a8 := 22041621
private abbrev a39 := 24894487
private abbrev a41 := 29223963
private abbrev w0 := ew 31 0xfffff 0x210842108421
private abbrev w1 := ew 31744 0x7fff00000 0xc6318c6318c6
private abbrev w2 := ew 0xf8000 0x3fff800000000 0x318c6318c6318
private abbrev w3 := ew 67586 0x3e0003e0 0x1084210842108
private abbrev w4 := ew 135172 0x1f0000007c00 0x421084210842
private abbrev w5 := ew 884736 0xfff000000000 0x30c30c30c30c30c
private abbrev w6 := ew 28311552 0xfff000000000000 0xc30c30c30c30c30
private abbrev w7 := ew 2164738 0x3f00003f000fc0 0x104104104104104
private abbrev w8 := ew 491520 0xfff000000000 0x30c30c30c30c30c
private abbrev w9 := ew 0xf00000 0xfff000000000000 0xc30c30c30c30c30
private abbrev w10 := ew 2164738 0x3f000fc0000fc0 0x104104104104104
private abbrev w11 := ew 4329476 0xfc0fc000003f000 0x41041041041041
private abbrev w12 := ew 27648 0xfff000 572662306
private abbrev w13 := ew 884736 0xff000000 0xcccccccc
private abbrev w14 := ew 67586 983280 0x44444444
private abbrev w15 := ew 27 4095 286331153
private abbrev w16 := ew 983040 0x7fe000000 0x6318c6318
private abbrev w17 := ew 67586 0xf801f 8867029256
private abbrev w18 := ew 135172 0x3e0003e0 0x84210842
private abbrev w19 := ew 270344 0xf8000 0x294a5294a5294
private abbrev w20 := ew 540688 0x3e007c0000000 0x210842108421
private abbrev w21 := ew 1082369 0x3f000fc003f 0x410410410410410
private abbrev w22 := ew 8658952 258048 0xaaaaaaaaaaaaaaa
private abbrev w23 := ew 17317904 0xfc0fc0fc0000000 0x41041041041041
private abbrev w24 := ew 15360 0xfff000000 0xc30c30c30c30c3
private abbrev w25 := ew 1082369 0x3f03f00003f 0x410410410410410
private abbrev w26 := ew 8658952 0xfc0000 0xaaaaaaaaaaaaaaa
private abbrev w27 := ew 33793 0xf00f00f 0
private abbrev w28 := ew 270344 3840 0xaaaaaaaa
private abbrev w29 := ew 540688 0xf0f00000 286331153
private abbrev w30 := ew 360448 0x3e000000 6650271942
private abbrev w31 := ew 0xb00000 0x7c0000000 0x6318c6318
private abbrev w32 := ew 2164738 0x7c1f003e0 0x84210842
private abbrev w33 := ew 491520 0xfff000 0x30c30c30c
private abbrev w34 := ew 0xf00000 0xfff000000 0xc30c30c30
private abbrev w35 := ew 2164736 0x3f000fc0 4363141380
private abbrev w36 := ew 4329472 0xfc0fc0000 0x41041041
private abbrev w37 := ew 15360 0xff0000 858993459
private abbrev w38 := ew 360448 31744 202950
private abbrev w39 := ew 0xb00000 0xf8000 811800
private abbrev w40 := ew 2164736 0xf83e0 67650
private abbrev w41 := ew 27 262143 0x41041041041041
private abbrev w42 := ew 15 0xffffff 0
private abbrev w43 := ew 884736 33521664 6650271942
private abbrev w44 := ew 28311552 0x7fe000000 0x6318c6318
private abbrev w45 := ew 15 65535 0
private abbrev w46 := ew 30720 33521664 6650271942
private abbrev w47 := ew 270344 31744 0x5294a5294
private abbrev w48 := ew 540688 0x7c1f00000 0x42108421
private abbrev w49 := ew 540688 232960 37449
private abbrev w50 := ew 11264 33521664 0x42108421
private abbrev w51 := ew 1082369 0x3e0f801f 8867029256
private abbrev w52 := ew 8658952 31744 0x56b5ad6b5
private abbrev w53 := ew 15360 4095 0xc30c30c3
private abbrev w54 := ew 1082368 258111 0x410410410
private abbrev w55 := ew 8658944 0 0xaaaaaaaaa
private abbrev w56 := ew 1025 28679 0
private abbrev w57 := ew 2050 229432 0
private abbrev w58 := ew 4100 448 599186
private abbrev w59 := ew 8200 3584 1198372
private abbrev w60 := ew 491520 0xff000000 0xcccccccc
private abbrev w61 := ew 67586 0xf000f0 0x44444444
private abbrev w62 := ew 135172 0xf0000f00 286331153
private abbrev w63 := ew 11264 1023 33825
private abbrev w64 := ew 1082368 31775 270600
private abbrev w65 := ew 8658944 0 710325
private abbrev w66 := ew 31744 4095 3355443
private abbrev w67 := ew 0xf8000 0xfff000 0xcccccc
private abbrev w68 := ew 33792 61455 0
private abbrev w69 := ew 67584 240 4473924
private abbrev w70 := ew 135168 983040 1118481
private abbrev w71 := ew 540672 0xf00f00 0
private abbrev w72 := ew 27648 511 4681
private abbrev w73 := ew 884736 32256 28086
private abbrev w74 := ew 819200 65280 139810
private abbrev w75 := ew 26214400 983040 838860
private abbrev w76 := ew 33792 455 0
private abbrev w77 := ew 0xf8000 0xffffc0000 0xc30c30c30c30c
private abbrev w78 := ew 32505856 0x3ffff000000000 0x30c30c30c30c30
private abbrev w79 := ew 2164736 0x3f000000fc0 0x4104104104104
private abbrev w80 := ew 4329472 0xfc003f000000 0x1041041041041
private abbrev w81 := ew 17317888 0x3f000fc003f000 0
private abbrev w82 := ew 30 32767 0x42108421
private abbrev w83 := ew 11 32767 0
private abbrev w84 := iw 33793 0xf801f0001f 0 1 0
private abbrev w85 := iw 27648 0xffffc0000 0x82082082082082 1 0
private abbrev w86 := ew 819200 0x3ff00000 4433514628
private abbrev w87 := ew 26214400 0x7c0000000 0x6318c6318
private abbrev w88 := ew 17317904 0x7fe0f8000 0x42108421
private abbrev w89 := ew 32505856 0x3fff800000000 0x318c6318c6318
private abbrev w90 := ew 1082368 0xfc003f 0x10410410410410
private abbrev w91 := ew 8658944 0 0x2aaaaaaaaaaaaa
private abbrev w92 := ew 2162690 0x3e0003e0 0x84210842
private abbrev w93 := ew 8650760 31744 0x5294a5294
private abbrev w94 := ew 17301520 0x7c1f00000 0x42108421
private abbrev w95 := ew 0xf00000 0xff000000 0xcccccccc
private abbrev w96 := ew 27648 0xffffc0000 0x82082082082082
private abbrev w97 := ew 31744 262143 0x30c30c30c30c3
private abbrev w98 := ew 2164736 0x3e0003e0 0x84210842
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z0 := close0 s8 (job0 a1 0x7ffffffff 8 [w46,w16,w17,w18,w47,w48])
def u1 : Job := ⟨a2,707599,0x3ffffffffffff,32,32,9,[(0xf781e,9)],[w1,w2,w84,w3,w4,w19,w20]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z1 : Restricted.SubRefute s8 a2 9 := Restricted.jobWith s8 u1 [] (by decide +kernel) (gc z0 ball_nil) ball_nil (by decide +kernel)
def z2 := mov s8 a3 z1 0x83f13bcad1ac28f5a820 8
def z3 := mov s8 a4 z1 0x8be1174db2545905bf0ebb6ccaae8a10020 14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z4 := close0 s8 (job0 777239 0x7ffffff 6 [ew 23552 261632 38347922,ew 753664 0x7fc0000 76695844,ew 33793 1838599 0,ew 67586 28728 76695844,ew 135172 0xe001c0 38347922,ew 540688 0x7038000 19173961])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z5 := close0 s8 (job0 20565011 0x7ffffff 6 [ew 19456 32704 0,ew 622592 2064384 38347922,ew 19922944 0x7e00000 76695844,ew 1082369 229831 76695844,ew 2164738 0xe00e38 38347922,ew 17317904 0x71c7000 19173961])
def z6 := mov s8 22729749 z5 0x2d58ae6e82d8b7a841 7
def z7 := mov s8 23812118 z5 0x52ecac3aaba2a2b9ba0a7ad8a00440 12
def z8 := mov s8 24140823 z4 0x20fc4ed1ac28f5a820 7
def z9 := mov s8 24870935 z4 0x8be1174d516416fc3accaae8a10020 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z10 := close0 s8 (job0 18400273 4095 5 [ew 17408 60 0,ew 557056 960 0,ew 17825792 3072 2730,ew 1082369 207 2730,ew 17317904 3888 1365])
def z11 := mov s8 19482642 z10 0xabf13a3e0f5a820 6
def z12 := mov s8 21647380 z10 0xb3dd353e2fc3a8a62840 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z13 := close0 s8 (job0 642067 16383 5 [ew 19456 1008 0,ew 622592 15360 10922,ew 33793 3123 0,ew 67586 204 10922,ew 540688 13056 5461])
def z14 := mov s8 709653 z13 0x8ae6e82d8b7a841 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z15 := close0 s8 (job0 743446 262143 5 [ew 22528 4032 74898,ew 720896 258048 149796,ew 67586 455 149796,ew 135172 28728 74898,w49])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z16 := close0 s8 (job0 7576576 262143 5 [ew 7168 63 37449,ew 229376 4032 74898,ew 7340032 258048 149796,ew 1082368 455 149796,ew 2164736 28728 74898,ew 4329472 232960 37449])
def z17 := mov s8 19942419 z13 0x83f13ac28f5a820 6
def z18 := mov s8 a7 z15 0x23374f11642aea31eb10020 9
def z19 := mov s8 a8 z15 0x313b46905a820 5
def z20 := mov s8 22708245 z13 0x7ce0f74f105becea2e2a10020 10
def z21 := mov s8 23091222 z13 0x52f0eb2aab9ba0a7ad8a00440 10
def z22 := mov s8 23789590 z13 0x14e7ab0fb3aab8a840 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z23 := close0 s8 (job0 21525 255 4 [ew 21504 240 170,ew 1025 51 0,ew 4100 12 170,ew 16400 192 85])
def z24 := mov s8 22550 z23 370720 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z25 := close0 s8 (job0 608274 255 4 [ew 18432 60 0,ew 589824 192 170,ew 67586 15 170,ew 540688 240 85])
def z26 := mov s8 622611 z23 0x9ba0c7a841 4
def z27 := mov s8 675860 z25 0x22b9ba0b62c41 5
def z28 := mov s8 720918 z23 0x62a6e8b20a10020 6
def z29 := mov s8 17843217 z25 0xc4e905a820 4
def z30 := mov s8 18382865 z25 0x84dd3c428e7ac20 6
def z31 := mov s8 19464210 z25 801451 2
def z32 := mov s8 19922963 z23 0x62b0eab28a00440 6
def z33 := mov s8 20992020 z25 0xc3acb9ba0b62c41 6
def z34 := mov s8 22020117 z23 0x18ac3acca2840 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z35 := close0 s8 (job0 20500 15 3 [ew 20480 12 10,ew 4100 3 10,ew 16400 12 5])
def z36 := mov s8 589842 z35 652750913 3
def z37 := mov s8 17825809 z35 820654144 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z38 := close0 s8 (job0 202758 255 3 [ew 6144 48 85,ew 196608 192 170,ew 67586 51 170,ew 135172 204 85])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z39 := close0 s8 (job0 236544 255 3 [ew 7168 15 85,ew 229376 240 170,ew 33792 51 0,ew 67584 12 170,ew 135168 192 85])
def z40 := mov s8 743424 z39 638410 2
def z41 := mov s8 3244035 z38 0xac590a31eb10020 6
def z42 := mov s8 3247104 z39 723137003 3
def z43 := mov s8 5248005 z38 0xb46905a820 4
def z44 := mov s8 5411840 z39 0x1917c6cc53e0ca296a 7
def z45 := mov s8 6494208 z39 754463402 3
def z46 := mov s8 7347200 z39 0x20fb46b0a3d6a 5
def z47 := mov s8 7569408 z39 0x8be11545905beccaae8a 8
def z48 := mov s8 20545536 z39 0x8be0fc45905beaca2e6a 8
def z49 := mov s8 22041600 z39 0x22f83f11b428f7296a 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z50 := close0 s8 (job0 202752 15 2 [ew 6144 3 5,ew 196608 12 10,ew 67584 3 10,ew 135168 12 5])
def z51 := mov s8 3244032 z50 0xac590a31eb 4
def z52 := mov s8 5248000 z50 756695402 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z53 := close0 s8 (job0 5125 7 1 [ew 5120 4 7,ew 1025 5 0,ew 4100 2 7])
def z54 := mov s8 6150 z53 370720 2
def z55 := mov s8 98307 z53 549955649 3
def z56 := mov s8 196614 z53 0x18a8b20a10020 5
def z57 := mov s8 3145731 z53 0x18aab28a00440 5
def z58 := mov s8 5242885 z53 0x62acca2840 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z59 := close0 s8 (job0 19475 31 1 [ew 19456 28 0,ew 1025 5 0,ew 2050 10 0,ew 16400 16 31])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z60 := close0 s8 (job0 574481 31 1 [ew 17408 6 0,ew 557056 24 0,ew 33793 11 0,ew 540688 20 31])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z61 := close0 s8 (job0 642048 31 1 [ew 19456 7 0,ew 622592 24 31,ew 33792 9 0,ew 67584 2 31,ew 540672 20 0])
def z62 := mov s8 688149 z59 0x9ba2b7a841 4
def z63 := mov s8 709632 z61 0x22b9ba0b62dea 5
def z64 := mov s8 18400256 z61 0x82f109b94ea2dea 6
def z65 := mov s8 18892818 z60 0xc4eaf5a820 4
def z66 := mov s8 19482624 z61 0x9b973c2d4e7aeaa 6
def z67 := mov s8 19942400 z61 0x20fc4eb0a3d6a 5
def z68 := mov s8 21626900 z60 0x7cdd3c3ece8a840 6
def z69 := mov s8 21647360 z61 0x26e54deec2acf5ba0a8ad8a 9
def z70 := mov s8 22708224 z61 0x7ce0f74f105becea2e2a 8
def z71 := mov s8 23068694 z59 0x30eb2eaa00440 5
def z72 := mov s8 23091200 z61 0x52f0eb2aab9ba0a7ad8a 8
def z73 := mov s8 23789568 z61 0x539eac3eceaae2a 6
private def h74 : List (Y stock1020) := [y z4,y z5,y z6,y z7,y z8,y z9,y z10,y z11,y z12,y z13,y z14,y z15,y z16,y z17,y z18,y z19,y z20,y z21,y z22,y z23,y z24,y z25,y z26,y z27,y z28,y z29,y z30,y z31,y z32,y z33,y z34,y z35,y z36,y z37,y z38,y z39,y z40,y z41,y z42,y z43,y z44,y z45,y z46,y z47,y z48,y z49,y z50,y z51,y z52,y z53,y z54,y z55,y z56,y z57,y z58,y z59,y z60,y z61,y z62,y z63,y z64,y z65,y z66,y z67,y z68,y z69,y z70,y z71,y z72,y z73]
def u74 : Job := ⟨a39,23776263,0xffffffffffff,0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0x9e79e79e79e79e79e79e79e79e79e79e69a69659659659659659659659649249249249249249238e38e38e38e38e38e38a28a28a2,9,xy h74,[iw 23552 0xfff000 0x222222222222 0x40041001000000001000001041040000040001040000000040000041001001041001001000001001001000000000000040000000 0,iw 753664 0xfff000000 0x444444444444 0x1040000040040000000041040001041000040001000040000000040041041000040000001040040040040000000000001000000 0,iw 24117248 0xfff000000000 0x888888888888 0x41041040001041040001000000000000001041001040000000001041041040000000000041040000000000001 0,iw 1082369 0xf00f00f 0x888888888888 0x41040041001040000000000001001000001000000040000001001001040040040001040041001040000000040001040000040000 0,iw 2164738 0xf0000f00f0 0x444444444444 0x1041000001041001001000000041000040000001040000000040041040001040040000040001040000001001001000001000 0,iw 4329476 0xf00f0000f00 0x222222222222 0x41041000041040040040000040001000000001040000041000001041040001040000000001040000040041000000040 0,iw 17317904 0xf00f00f00000 0x111111111111 0x1041041041041000041041041040041000000000000000000000000000000001000000000000000000 0]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z74 : Restricted.SubRefute s8 a39 9 := Restricted.jobWith s8 u74 [] (by decide +kernel) (xySound h74) ball_nil (by decide +kernel)
def z75 := mov s8 29196315 z0 0x94e3274db2c4590bbaada31eb10020 12
def u76 : Job := ⟨a41,19450891,0xfffffffffffffff,32,32,9,[(29196315,9)],[w85,w5,w6,w21,w7,w22,w23]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z76 : Restricted.SubRefute s8 a41 9 := Restricted.jobWith s8 u76 [] (by decide +kernel) (gc z75 ball_nil) ball_nil (by decide +kernel)
def z77 := mov s8 31388701 z76 0xb562b9ba4d82d8b7a841 8
def z78 := mov s8 32471070 z76 0x52ecac3aedaae8a8ae6e9360a7ad8a00440 14
def z79 := mov s8 30438429 z0 0xc4ef2b46905a820 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z80 := close0 s8 (job0 0xf7bc0f 0xfffffffffffffff 8 [w24,w8,w9,w25,w10,w11,w26])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z81 := close0 s8 (job0 912411 0xffffffff 7 [w12,w13,w27,w14,w28,w29])
def z82 := mov s8 979997 z81 0x22b9ba4d82d8b7a841 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z83 := close0 s8 (job0 27059225 0x7ffffffff 7 [ew 25600 0xffc00 0x84210842,w86,w87,ew 1082369 32537631 8867029256,ew 8658952 992 0x5ad6b5ad6,w88])
def z84 := mov s8 28141594 z83 0x2afc4ef2a3e0f5a820 7
def z85 := mov s8 28339227 z81 0x20fc4ef2ac28f5a820 7
def z86 := mov s8 30306332 z83 0xb3dd36c94f8bf0ebb68a62840 10
def z87 := mov s8 31359005 z81 0x2537ca0f74db2c416fbbacda2e2a10020 13
def z88 := mov s8 31488030 z81 0x52f0ebb6caaae6e9360a7ad8a00440 12
def z89 := mov s8 32440350 z81 0x1ae535eac3eeeb36ab8a840 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z90 := close0 s8 (job0 878618 0xfffff 6 [ew 26624 65280 139810,ew 851968 983040 838860,ew 67586 3855 279620,ew 270344 240 699050,ew 540688 0xff000 69905])
def z91 := mov s8 946204 z90 0x8ae6e9360b62c41 6
def z92 := mov s8 26240025 z90 0x313bca905a820 5
def z93 := mov s8 27033625 z90 0x253849d36cb10bba8d7ac20 9
def z94 := mov s8 28114970 z90 820754091 3
def z95 := mov s8 29388828 z90 0xc3aedb2e6e9360b62c41 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z96 := close0 s8 (job0 0xb5ac0b 0x7ffffffff 6 [w50,w30,w31,w51,w32,w52])
def z97 := mov s8 0xd6b40d z96 0x2d58ae4d82d8b7a841 7
def z98 := mov s8 0xe7380e z96 0x52ecabb6aba2a2b9360a7ad8a00440 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z99 := close0 s8 (job0 0xf7bc00 0xfffffffff 6 [w53,w33,w34,w54,w35,w36,w55])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z100 := close0 s8 (job0 25976856 65535 5 [ew 24576 240 8738,ew 786432 3840 17476,ew 25165824 61440 34952,ew 8658952 15 61166,ew 17317904 65520 4369])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z101 := close0 s8 (job0 844825 262143 5 [ew 25600 4032 74898,ew 819200 258048 149796,ew 33793 29127 0,ew 270344 56 224694,w49])
def z102 := mov s8 27289626 z101 0x313bcaaf5a820 5
def z103 := mov s8 30277660 z101 0x2537c9d36cb0fbbacd8a840 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z104 := close0 s8 (job0 31775 2097151 5 [ew 31744 2093056 1797558,w56,w57,w58,w59,ew 16400 1835008 299593])
def z105 := mov s8 0xf801f z104 0x18b9ba4d8b20b7a841 7
def z106 := mov s8 32505887 z104 0x14b62b0ebb6ccaae8a00440 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z107 := close0 s8 (job0 506895 0xffffffff 5 [w37,w60,ew 33793 0xf0f000f 0,w61,w62,ew 270344 61440 0xaaaaaaaa])
def z108 := mov s8 0xf03c0f z107 0x20fbcad1ac28f5a820 7
def z109 := mov s8 0xf7800f z107 0x8be116c9516416fbb6ccaae8a10020 12
def z110 := mov s8 25625 z23 438370 2
def z111 := mov s8 26650 z23 0x6b16a18820 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z112 := close0 s8 (job0 811032 511 4 [ew 24576 56 146,ew 786432 448 292,ew 270344 7 438,ew 540688 504 73])
def z113 := mov s8 819225 z23 0x9ba4c7a862 4
def z114 := mov s8 917532 z23 0x26e9322a00860 5
def z115 := mov s8 25190424 z112 806642 2
def z116 := mov s8 25952280 z112 0x74db2c3aed 4
def z117 := mov s8 27263002 z23 0x30ebb2aa18820 5
def z118 := mov s8 29360156 z23 0x30ebb2ca00860 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z119 := close0 s8 (job0 473102 0xfffff 4 [ew 14336 61440 209715,ew 458752 983040 838860,ew 67586 61455 279620,ew 135172 983280 69905,ew 270344 3840 699050])
def z120 := mov s8 0xb5800b z119 0x2326caf1642ada31eb10020 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z121 := close0 s8 (job0 0xb5ac00 0xfffff 4 [w63,w38,w39,w64,w40,w65])
def z122 := mov s8 0xd0340d z119 0x2f2b46905a820 5
def z123 := mov s8 0xd6b400 z121 0xb562b9360b62dea 6
def z124 := mov s8 0xe73800 z121 0x52ecabb6aba2a2b9360a7ad8a 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z125 := close0 s8 (job0 0xffc00 0xffffff 4 [w66,w67,w68,w69,w70,ew 270336 0 0xaaaaaa,w71])
def z126 := mov s8 32537600 z125 0x20fc4ef2b46b0a3d6a 7
def z127 := mov s8 33521664 z125 0x8be1174db2545905bf0ebb6ccaae8a 12
def z128 := mov s8 24600 z35 438370 2
def z129 := mov s8 786456 z35 652816482 3
def z130 := mov s8 25165848 z35 820752482 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z131 := close0 s8 (job0 9741321 65535 3 [ew 9216 3840 4369,ew 294912 61440 8738,ew 9437184 0 52428,ew 1082369 65295 17476,ew 8658952 240 48059])
def z132 := mov s8 0xa5280a z131 0xabef2a3e0f5a820 6
def z133 := mov s8 0xc6300c z131 0xb3db253e2fbb68a62840 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z134 := close0 s8 (job0 371723 262143 3 [ew 11264 32256 37449,ew 360448 229376 224694,ew 33793 232967 0,ew 67586 28728 74898,ew 270344 448 187245])
def z135 := mov s8 439309 z134 0x8ae4d82d8b7a841 6
def z136 := mov s8 0xb02c0b z134 0x83ef2ac28f5a820 6
def z137 := mov s8 0xd6800d z134 0x7ca0f6caf05becda2e2a10020 10
def z138 := mov s8 0xe0380e z134 0x52eedb2aab9360a7ad8a00440 10
def z139 := mov s8 0xe7000e z134 0x14d7aaefb36ab8a840 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z140 := close0 s8 (job0 304137 255 2 [ew 9216 48 85,ew 294912 192 170,ew 33793 243 0,ew 270344 12 255])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z141 := close0 s8 (job0 337930 511 2 [ew 10240 448 73,ew 327680 0 438,ew 67586 455 146,ew 270344 56 365])
def z142 := mov s8 405516 z141 0x22b9360b62c41 5
def z143 := mov s8 9446409 z141 0xbca905a820 4
def z144 := mov s8 9732105 z141 0x849b2bc28d7ac20 6
def z145 := mov s8 0xa0280a z140 0xbcaaf5a820 4
def z146 := mov s8 0xa5000a z141 767659 2
def z147 := mov s8 0xc0300c z141 0xbb6cb9360b62c41 6
def z148 := mov s8 0xc6000c z140 0x7c9b2bbecd8a840 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z149 := close0 s8 (job0 15375 4095 2 [ew 15360 3840 4095,ew 1025 771 0,ew 2050 3084 0,ew 4100 48 1365,ew 8200 192 2730])
def z150 := mov s8 491535 z149 0x62e4d8b20b7a841 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z151 := close0 s8 (job0 912384 32767 2 [w72,w73,ew 33792 3591 0,ew 67584 56 9362,ew 270336 0 23405,ew 540672 29120 0])
def z152 := mov s8 979968 z151 0x8ae6e9360b62dea 6
def z153 := mov s8 0xf0000f z149 0x52d8abb6ccaae8a00440 8
def z154 := mov s8 28339200 z151 0x83f13bcab0a3d6a 6
def z155 := mov s8 31358976 z151 0x2537ca0f74db2c416fbbacda2e2a 11
def z156 := mov s8 31488000 z151 0x52f0ebb6caaae6e9360a7ad8a 10
def z157 := mov s8 32440320 z151 0x6b94d7ab0fbbacdaae2a 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z158 := close0 s8 (job0 27059200 0xfffff 2 [ew 25600 255 69905,w74,w75,ew 1082368 3855 279620,ew 8658944 0 768955,ew 17317888 0xff0f0 0])
def z159 := mov s8 28141568 z158 0xabf13bca8f83d6a 6
def z160 := mov s8 30306304 z158 0x2cf74db253e2fc3aeda298a 9
def z161 := mov s8 9225 z53 438370 2
def z162 := mov s8 10250 z53 0x6b16a18820 4
def z163 := mov s8 294921 z53 617064546 3
def z164 := mov s8 393228 z53 0x9322a00860 4
def z165 := mov s8 0xa0000a z53 0xbb2aa18820 4
def z166 := mov s8 0xc0000c z53 0xbb2ca00860 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z167 := close0 s8 (job0 371712 511 1 [ew 11264 63 73,ew 360448 448 438,w76,ew 67584 56 146,ew 270336 0 365])
def z168 := mov s8 439296 z167 0x22b9360b62dea 5
def z169 := mov s8 878592 z167 638410 2
private def h170 : List (Y stock1020) := [y z1,y z2,y z3,y z74,y z76,y z77,y z78,y z0,y z75,y z79,y z80,y z81,y z82,y z83,y z84,y z85,y z86,y z87,y z88,y z89,y z90,y z91,y z92,y z93,y z94,y z95,y z4,y z96,y z97,y z98,y z99,y z5,y z6,y z7,y z8,y z9,y z10,y z11,y z12,y z100,y z13,y z14,y z15,y z101,y z16,y z17,y z18,y z19,y z20,y z21,y z22,y z102,y z103,y z104,y z105,y z106,y z107,y z108,y z109,y z23,y z24,y z110,y z111,y z25,y z26,y z27,y z28,y z112,y z113,y z114,y z29,y z30,y z31,y z32,y z33,y z34,y z115,y z116,y z117,y z118,y z119,y z120,y z121,y z122,y z123,y z124,y z125,y z126,y z127,y z35,y z128,y z36,y z129,y z37,y z130,y z38,y z39,y z40,y z41,y z42,y z43,y z44,y z45,y z46,y z47,y z48,y z49,y z131,y z132,y z133,y z134,y z135,y z136,y z137,y z138,y z139,y z50,y z51,y z52,y z140,y z141,y z142,y z143,y z144,y z145,y z146,y z147,y z148,y z149,y z150,y z151,y z152,y z153,y z154,y z155,y z156,y z157,y z158,y z159,y z160,y z53,y z54,y z161,y z162,y z55,y z56,y z163,y z164,y z57,y z58,y z165,y z166,y z59,y z167,y z168,y z60,y z61,y z62,y z63,y z169]
def u170 : Job := ⟨a0,23776271,0x7ffffffffffffffffffffff,0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0xa69a69a69a69a69a69a69a69a69a69a28a28a28a28a28a28a28a28a28a28a28a289e79e79e79e79e79e79e79e79e79e79e79e79e79e69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a59659659659659659659659659659659659249249249249249249249248e38e38e38e38e28a28a1861861861,11,xy h170,[iw 31744 0x1fffff0000000 0x60c183060c183060c18306 0x40000000041041041041000000000001001001000040040040040000000040040040000000000041000000001000001041040001000000000040041040040041040041001001000000001000041001001001001000000000000000040000000000000001040000040040000000000001000000001000 0,iw 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x1041041000000041041000000040041000001001001001000001000001001000000001000040001000000001040001040040000040000041001041040001000000000001041040040040040040040040040000000000000001000000000000040001000001000040000000040000000000040 0,iw 32505856 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x41041041041000000041041041041000000000000041041000000000041040001000000041000000000000000000041040001041040001000000001000000000000000041041041041041040001001040000000000000041041000000000000000000001000000041000000000001040000040000000001 0,iw 1082369 0xfe0007f000007f 0x20408102040810204081020 0x40000000000041000040040040040041001040000000000041041000041000001041000000041000000001000000040041001041040000040000001041041001001000040041040041001000000000001041040000000001000041040000040000040000041000041041001001000000000041000000000 0,iw 2164738 0x1fc0000003f800003f80 0x8102040810204081020408 0x1040041000040040041000001001040040001000040000041000041040041000000040040040041000000041000000001041001040000001040000040041041000041041040040000040040000000001000001040000040040041001000001000001000040041040000041000041000040000040000000 0,iw 4329476 0xfe0007f000000001fc000 0x2040810204081020408102 0x40001040041001001001001041000001040000040001000000041041001040040000001001001040040000000041000001041041000000000001040001041000041041001040001041040000000000000040000001040040001040041000000040000040001041001000000041040040001000001000000 0,iw 8658952 0xfe00000 0x54a952a54a952a54a952a54 0x1041040001000041000041000041000000000000000000000000000000001041000000000000001041041041041041040040040040000000000000000000041041041000001041040001040000000000001041041041001041001041041041040000001000000000000000000000000000000000040000 0,iw 17317904 0x7f0003f8001fc0000000000 0x1020408102040810204081 0x1040041041041041041041000000000001000041041041041041041041041041041041040001041041041001040000000000000041041041000000000000000000000000000000001041000000000000000001000000000000000000001041040000000000000000000000001000000000000000 0]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x170_0 : (u170.roots.take 1).all (Restricted.closeWith u170 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x170_1 : ((u170.roots.drop 1).take 1).all (Restricted.closeWith u170 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x170_2 : ((u170.roots.drop 2).take 1).all (Restricted.closeWith u170 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x170_3 : ((u170.roots.drop 3).take 1).all (Restricted.closeWith u170 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x170_4 : ((u170.roots.drop 4).take 1).all (Restricted.closeWith u170 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x170_5 : (u170.roots.drop 5).all (Restricted.closeWith u170 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z170 : Restricted.SubRefute s8 a0 11 := Restricted.jobWith s8 u170 [] (by decide +kernel) (xySound h170) ball_nil (all_first u170.roots (Restricted.closeWith u170 []) 1 x170_0 (all_next u170.roots (Restricted.closeWith u170 []) 1 1 x170_1 (all_next u170.roots (Restricted.closeWith u170 []) 2 1 x170_2 (all_next u170.roots (Restricted.closeWith u170 []) 3 1 x170_3 (all_next u170.roots (Restricted.closeWith u170 []) 4 1 x170_4 x170_5)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z171 : Restricted.SubRefute s8 a0 10 := Restricted.smaller _ z170 (by decide)
def z172 := mov s7 a39 z74 0xc5a71611c258540 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z173 := close0 s7 (job0 a41 0xfffffffffffffff 8 [w41,w5,w6,w21,w7,w22,w23])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z174 := close0 s7 (job0 31388701 0xfffffffffffffff 8 [ew 29 262143 0x41041041041041,ew 950272 0xffffc0000000 0x208208208208208,ew 30408704 0xfff000000000000 0xc30c30c30c30c30,ew 1082369 0xfc0fc003f 0x410410410410410,ew 4329476 0x3f03f000000fc0 0x82082082082082,ew 8658952 258048 0xb2cb2cb2cb2cb2c,ew 17317904 0xfc0fc003f000000 0x41041041041041])
def z175 := mov s7 32471070 z174 0xabf13bcad1a3e0f5a820 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z176 := close0 s7 (job0 a2 0x3ffffffffffff 7 [w0,w2,ew 33793 0xf801f0001f 0,w3,w4,w19,w20])
def z177 := mov s7 a3 z176 0x83f13bcad1ac28f5a820 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z178 := close0 s7 (job0 a4 0x3ffffffffffff 7 [w0,ew 0xf8000 0x7fff00000 0xc6318c6318c6,w89,ew 1081345 32505887 0x1084210842108,ew 2162690 0xf8000003e0 0x421084210842,ew 4325380 0x1f003e007c00 0,ew 8650760 0xf8000 0x294a5294a5294,ew 17301520 0x3e007c0000000 0x210842108421])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z179 := close0 s7 (job0 33553408 0x3fffffffffffff 7 [w77,w78,w90,w79,w80,w91,w81])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z180 := close0 s7 (job0 0xf7bc0f 0xfffffffffffffff 7 [w42,w8,w9,w25,w10,w11,w26])
def z181 := mov s7 777239 z4 0x271611c258540 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z182 := close0 s7 (job0 912411 0xffffffff 6 [w15,w13,w27,w14,w28,w29])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z183 := close0 s7 (job0 979997 0xffffffff 6 [ew 29 4095 286331153,ew 950272 0xfff00000 0x88888888,ew 33793 0xf0f00f 0,ew 135172 0xf0000f0 572662306,ew 270344 3840 0xcccccccc,ew 540688 0xf00f0000 286331153])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z184 := close0 s7 (job0 a1 0x7ffffffff 6 [w82,w16,w17,w18,w47,w48])
def z185 := mov s7 7576583 z5 0x3169c48c111c258540 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z186 := close0 s7 (job0 0xf7bc00 0xfffffffff 6 [w33,w34,w54,w35,w36,w55])
def z187 := mov s7 22729749 z5 0xc56d572e2b0b88b62c0a81261105e0 12
def z188 := mov s7 23812118 z5 0x1cb52ecaaaf0ea2a2e0b88a02d8a8126078440 15
def z189 := mov s7 24140823 z4 0x9c60fc4ed1ac28f611c250560 10
def z190 := mov s7 24894464 z4 0x26f8ce1154dd16416f0388c12c2ac12c2a8680 15
def z191 := mov s7 28339227 z182 0x20fc4ef2ac28f5a820 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z192 := close0 s7 (job0 29196315 0x7ffffffff 6 [ew 27 32767 0x42108421,w43,w44,ew 1081345 0xf801f 8867029256,w92,w93,w94])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z193 := close0 s7 (job0 30306332 0x7ffffffff 6 [ew 28 1023 0x42108421,ew 917504 33521664 8867029256,ew 29360128 0x7fe000000 0x421084210,ew 4329476 0x3e0f801f 0x84210842,ew 8658952 992 0x739ce739c,ew 17317904 0x7c1f07c00 0x42108421])
def z194 := mov s7 30438429 z184 0xc4ef2b46905a820 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z195 := close0 s7 (job0 31359005 0xffffffff 6 [ew 29 4095 286331153,ew 950272 0xfff000 572662306,ew 30408704 0xff000000 0xcccccccc,ew 1081345 61455 0x44444444,ew 4325380 0xf0f00f0 0,ew 8650760 3840 0xaaaaaaaa,ew 17301520 0xf0f00000 286331153])
def z196 := mov s7 31488030 z183 0xc4ef2b46af5a820 6
def z197 := mov s7 32440350 z195 0x2afc4ef2b468f83c20 7
def z198 := mov s7 5411845 z10 0xc5a712304470940 6
def z199 := mov s7 6494214 z10 0x9daaf8cf11a3e0f23160111c250020 12
def z200 := mov s7 21647380 z10 0xb4d5373e2f0388a62a84c0040 10
def z201 := mov s7 236551 z13 0x9c48c111c258540 6
def z202 := mov s7 709653 z13 0x72e2b0b88b62c0a81261105e0 10
def z203 := mov s7 743446 z15 0x9c58470961 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z204 := close0 s7 (job0 878618 0xfffff 5 [ew 26 255 69905,ew 851968 983040 838860,ew 67586 3855 279620,ew 270344 240 699050,ew 540688 0xff000 69905])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z205 := close0 s7 (job0 946204 0xfffff 5 [ew 28 255 69905,ew 917504 0xff000 559240,ew 135172 61455 139810,ew 270344 240 838860,ew 540688 986880 69905])
def z206 := mov s7 7347207 z13 0x20fb4eb0a3c8c111c250560 9
def z207 := mov s7 7576576 z15 0x2d374590ab88c12e8478941 9
def z208 := mov s7 a7 z16 0x3169c58458540 5
def z209 := mov s7 a8 z15 0x271c4ed1a402a611c200560 9
def z210 := mov s7 22729728 z13 0x26f84d5372b105bc0e202cb0aa8488580 13
def z211 := mov s7 23091222 z13 0x53b0bb2aae0b88a02d8a8126078440 12
def z212 := mov s7 23812096 z13 0x7296e7ae6bc3c0e2002bb2aa488580 12
def z213 := mov s7 26240025 z204 0x313bca905a820 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z214 := close0 s7 (job0 27033625 0xfffff 5 [ew 25 255 69905,w74,w75,ew 1081345 3855 279620,ew 8650760 240 699050,ew 17301520 0xff000 69905])
def z215 := mov s7 28114970 z214 0xabf13bca8f83c20 6
def z216 := mov s7 29388828 z205 826002129 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z217 := close0 s7 (job0 31775 2097151 5 [ew 31 4095 299593,w56,w57,w58,w59,ew 16400 1835008 299593])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z218 := close0 s7 (job0 0xffc00 0xffffff 5 [w67,w68,w69,w70,ew 270336 0 0xaaaaaa,w71])
def z219 := mov s7 32537600 z218 0x20fc4ef2b46b0a3d6a 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z220 := close0 s7 (job0 0xb5ac0b 0x7ffffffff 5 [w83,w30,w31,w51,w32,w52])
def z221 := mov s7 21525 z23 407308608 3
def z222 := mov s7 22550 z23 0x160611c250020 5
def z223 := mov s7 25625 z23 0x1a4611c218940 5
def z224 := mov s7 26650 z23 0x1a4581847086250020 7
def z225 := mov s7 202758 z25 0x2712304470961 5
def z226 := mov s7 236544 z23 0x22e2304a02a0478960 7
def z227 := mov s7 675860 z25 0x72e2b0b88b62e0498441 8
def z228 := mov s7 743424 z23 0x6380e230409aa2480960 8
def z229 := mov s7 5248005 z25 0xb4e902302a111c200560 8
def z230 := mov s7 5411840 z25 0xb4e908b9eb61141 6
def z231 := mov s7 6494208 z25 0x5bacb9aeae22c2b89181 8
def z232 := mov s7 7347200 z23 0x18ab388c12aa4a0960 7
def z233 := mov s7 20992020 z25 0x1cbc3acb0b88b62e0498441 9
def z234 := mov s7 22041600 z23 0x7298e0388c12b04b0a80 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z235 := close0 s7 (job0 884763 32767 4 [ew 27 511 4681,w73,ew 32769 3591 0,ew 65538 56 9362,ew 262152 448 18724,ew 524304 28672 4681])
def z236 := mov s7 983070 z235 572480 2
def z237 := mov s7 28311579 z235 0x83f13bcab0a3c20 6
def z238 := mov s7 30408733 z235 0x20fc4ef2b428f10020 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z239 := close0 s7 (job0 0xb5ac00 0xfffff 4 [w38,w39,w64,w40,w65])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z240 := close0 s7 (job0 30277660 262143 4 [ew 28 63 37449,ew 917504 4032 74898,ew 29360128 258048 149796,ew 4325380 29127 0,ew 8650760 56 224694,ew 17301520 232960 37449])
def z241 := mov s7 33521664 z125 0x8be1174db2545905bf0ebb6ccaae8a 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z242 := close0 s7 (job0 0xf7800f 0xffffffff 4 [w45,ew 491520 0xff0000 858993459,w95,ew 1081345 983055 0x44444444,ew 2162690 0xf0000f0 286331153,ew 4325380 0xf0f00f00 0,ew 8650760 61440 0xaaaaaaaa])
def z243 := mov s7 20500 z35 397762 2
def z244 := mov s7 24600 z35 0x6918470862 4
def z245 := mov s7 202752 z35 0x8b88c81162 4
def z246 := mov s7 5248000 z35 0xb388ca1142 4
def z247 := mov s7 608274 z38 0x2717098220961 5
def z248 := mov s7 622611 z39 0x9c58458540 4
def z249 := mov s7 720918 z39 0x7c66f0898450961 6
def z250 := mov s7 819225 z39 0x2719418458d40 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z251 := close0 s7 (job0 851994 511 3 [ew 26 63 73,ew 851968 448 438,ew 65538 7 146,ew 262152 56 292,ew 524304 448 73])
def z252 := mov s7 917532 z39 0x2117c67093d8458d42 7
def z253 := mov s7 3244035 z39 0x2b1a302b78540 5
def z254 := mov s7 3247104 z38 0xac590a304b78941 6
def z255 := mov s7 7569408 z39 0x8be11545905beccaae8a 8
def z256 := mov s7 17843217 z38 0xc46907082a6088200560 8
def z257 := mov s7 18382865 z39 0x1ecc468f53e6c2280a81160 9
def z258 := mov s7 19464210 z39 0x53e2ac458aabe6c2282a81161 10
def z259 := mov s7 19922963 z39 0x83f11ac28f0058450560 8
def z260 := mov s7 20545536 z39 0x8be0fc45905beaca2e6a 8
def z261 := mov s7 22020117 z39 0x83f11b428f0098450960 8
def z262 := mov s7 25952280 z251 0x90c2384b1098ee1 6
def z263 := mov s7 26214425 z251 0xc4ef2a4020 4
def z264 := mov s7 27263002 z39 0xc46f0abd8458d41 6
def z265 := mov s7 29360156 z39 0xc46f0b3d8458d42 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z266 := close0 s7 (job0 371723 262143 3 [ew 11 511 0,ew 360448 229376 224694,ew 33793 232967 0,ew 67586 28728 74898,ew 270344 448 187245])
def z267 := mov s7 0xb02c0b z266 0x83ef2ac28f5a820 6
def z268 := mov s7 589842 z50 655757665 3
def z269 := mov s7 786456 z50 0x9c65061163 4
def z270 := mov s7 3244032 z50 0xac590a31eb 4
def z271 := mov s7 17825809 z50 0xc469061160 4
def z272 := mov s7 25165848 z50 0xc46f061163 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z273 := close0 s7 (job0 337930 511 2 [ew 10 63 0,ew 327680 0 438,ew 67586 455 146,ew 270344 56 365])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z274 := close0 s7 (job0 371712 511 2 [ew 360448 448 438,w76,ew 67584 56 146,ew 270336 0 365])
def z275 := mov s7 878592 z274 638410 2
def z276 := mov s7 9446409 z273 0xbca905a820 4
def z277 := mov s7 0xb02c00 z274 0x20fbcab0a3d6a 5
def z278 := mov s7 26240000 z274 0x24f83f12bc28f7296a 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z279 := close0 s7 (job0 979968 32767 2 [ew 950272 32704 18724,w76,ew 135168 3584 4681,ew 270336 0 28086,ew 540672 28728 0])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z280 := close0 s7 (job0 0xc6300c 65535 2 [ew 12 255 0,ew 393216 3840 17476,ew 0xc00000 61440 34952,ew 4329476 65295 4369,ew 8658952 240 61166])
def z281 := mov s7 31358976 z151 0x2537ca0f74db2c416fbbacda2e2a 11
def z282 := mov s7 31488000 z279 0x313bcad1abd6a 5
def z283 := mov s7 32440320 z151 0x6b94d7ab0fbbacdaae2a 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z284 := close0 s7 (job0 439309 262143 2 [ew 13 511 0,ew 425984 258048 149796,ew 33793 32263 0,ew 135172 229432 37449,ew 270344 448 224694])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z285 := close0 s7 (job0 0xd6800d 262143 2 [ew 13 511 0,ew 425984 32256 37449,ew 0xd00000 229376 224694,ew 1081345 3591 74898,ew 4325380 258104 0,ew 8650760 448 187245])
def z286 := mov s7 0xe0380e z284 0x2f2b46af5a820 5
def z287 := mov s7 0xe7000e z285 0xabef2b468f83c20 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z288 := close0 s7 (job0 30306304 0xfffff 2 [ew 917504 4080 279620,ew 29360128 0xff000 559240,ew 4329472 61680 69905,ew 8658944 0 978670,ew 17317888 986895 0])
def z289 := mov s7 17425 z53 0x7098220940 4
def z290 := mov s7 18450 z53 0x709606088250020 6
def z291 := mov s7 101376 z53 0x20c1280a78960 5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z292 := close0 s7 (job0 337920 7 1 [ew 327680 0 6,ew 67584 7 2,ew 270336 0 5])
def z293 := mov s7 608256 z53 0x62a6c1020a70960 6
def z294 := mov s7 3148800 z53 0x18aab04aa0960 5
def z295 := mov s7 9446400 z292 791298410 3
def z296 := mov s7 17843200 z53 0x18ac304aa09c0 5
def z297 := mov s7 7175 z59 0x8c111c258540 5
def z298 := mov s7 11275 z59 0x8d191c358540 5
def z299 := mov s7 168965 z60 0x2712304470940 5
def z300 := mov s7 229383 z61 0x9c5c258540 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z301 := close0 s7 (job0 405516 511 1 [ew 12 63 0,ew 393216 448 292,ew 135172 455 73,ew 270344 56 438])
def z302 := mov s7 425997 z61 0x2129c23010d6370940 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z303 := close0 s7 (job0 439296 511 1 [ew 425984 504 292,ew 33792 63 0,ew 135168 448 73,ew 270336 0 438])
def z304 := mov s7 688149 z61 0x22e2384b02a04989e0 7
def z305 := mov s7 709632 z59 0x5382e22a6b02a2478580 8
def z306 := mov s7 946176 z303 638410 2
def z307 := mov s7 5406725 z61 0xb2e909ae2e12c02509e0 8
def z308 := mov s7 6297606 z60 0xb4eaf23160111c250020 8
def z309 := mov s7 6488070 z61 0x26eb4d6eaae2e12c22509e1 9
def z310 := mov s7 7340039 z61 0x83ed3ac28f005c250560 8
def z311 := mov s7 9732105 z167 0x84af0a346b78d40 6
def z312 := mov s7 0xa5000a z167 0x1706c2ebab46b78d41 7
def z313 := mov s7 0xc0300c z301 772817 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z314 := close0 s7 (job0 0xc63000 255 1 [ew 393216 15 68,ew 0xc00000 240 136,ew 4329472 255 17,ew 8658944 0 238])
def z315 := mov s7 0xd68000 z167 0x7ca0f6caf05becda2e2a 8
def z316 := mov s7 0xe0000e z61 0x9c2f3b42af10d6370941 8
def z317 := mov s7 0xe03800 z303 0xbcad1abd6a 4
def z318 := mov s7 0xe70000 z167 0x535eabbecdaae2a 6
def z319 := mov s7 21626900 z61 0x74df353b0ab3e2e2284a81162 10
def z320 := mov s7 21647360 z60 0x153c3c0e202ca89180 7
def z321 := mov s7 22708224 z61 0x7ce0f74f105becea2e2a 8
def z322 := mov s7 23068694 z61 0x30bb3aaa2384b0aa04989e1 9
def z323 := mov s7 23091200 z59 0x1cb5382e22c0bc2ac4a8580 9
def z324 := mov s7 23789568 z61 0x539eac3eceaae2a 6
def z325 := mov s7 27033600 z167 0x20f6cb105beeda2e6a 7
def z326 := mov s7 28114944 z167 0x1eac3eedaae6a 5
def z327 := mov s7 29388800 z303 0x93e2fc4af1b3dca 6
private def h328 : List (Y stock1017) := [y z172,y z173,y z174,y z175,y z176,y z177,y z178,y z179,y z180,y z181,y z182,y z183,y z184,y z185,y z186,y z187,y z188,y z189,y z190,y z191,y z192,y z193,y z194,y z195,y z196,y z197,y z198,y z199,y z200,y z201,y z202,y z203,y z204,y z205,y z206,y z207,y z208,y z209,y z210,y z211,y z212,y z213,y z214,y z215,y z216,y z217,y z218,y z219,y z220,y z221,y z222,y z223,y z224,y z225,y z226,y z227,y z228,y z229,y z230,y z231,y z232,y z233,y z234,y z235,y z236,y z237,y z238,y z239,y z240,y z241,y z242,y z243,y z244,y z245,y z246,y z247,y z248,y z249,y z250,y z251,y z252,y z253,y z254,y z255,y z256,y z257,y z258,y z259,y z260,y z261,y z262,y z263,y z264,y z265,y z266,y z267,y z268,y z269,y z270,y z271,y z272,y z273,y z274,y z275,y z276,y z277,y z278,y z279,y z280,y z281,y z282,y z283,y z284,y z285,y z286,y z287,y z288,y z289,y z290,y z291,y z292,y z293,y z294,y z295,y z296,y z297,y z298,y z299,y z300,y z301,y z302,y z303,y z304,y z305,y z306,y z307,y z308,y z309,y z310,y z311,y z312,y z313,y z314,y z315,y z316,y z317,y z318,y z319,y z320,y z321,y z322,y z323,y z324,y z325,y z326,y z327]
def u328 : Job := ⟨a0,23776271,0x7ffffffffffffffffffffff,0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a279e79e79e79e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a69a69a69a59659659659659659659659659659659649249249249249249249249249249249248e38e38e38e38e38e38e38e38e28a28a2861860,10,xy h328,[iw 31 0xfffffff 0x1020408102040810204081 0x41041040041001040041000000000001040040000000001041041040001000000041040041040041000001000000000000001000000041000000000001040000040040000001001041001001000000000041000000001001000040000000000000000000000001000001000000000040000000000 0,iw 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x40000041000000041000040001001000000000000001041041000001040001000001000001041000001040000040041040040040001000000000000001001040000001040001041000040000001041040040041000040040040001000000000000001001000040040000000000000000040000000 0,iw 32505856 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x1041041041041040000041041040000001000000040000041040000041001000000000000000000001041041040041040000000001040000000001041041041040001040000000000000000041041040000000000000000000000001041040000001000000 0,iw 1082369 0xfe0007f000007f 0x20408102040810204081020 0x41001041001041041001041000041001000000040000000000041001001041000041001000000040041000041000041001000001000000001040040040041040001000001000040040001040041001000000001040001040000000041040001040041000040000001000001000000000000040000 0,iw 2164738 0x1fc0000003f800003f80 0x8102040810204081020408 0x40040000041040000041040040000041041041040040001040000000041000041000041041001000001040040000040041040000041000001001000001001040001001000001040001040040000040040000001001040001040000040001001001000041040000000040000040000000000001000 0,iw 4329476 0xfe0007f000000001fc000 0x2040810204081020408102 0x1040000000000000000001040000000000000000001001041041041040000000000000001041041041041041041001041001041041001040041001040001000000040040040000000000000001040001000000041040000001000001000000000000000001040000000000001000000000000040 0,iw 8658952 0xfe00000 0x54a952a54a952a54a952a54 0x1041041040000000000001041040041000001040041001040041040000000000000000000000000041001000000000041041041041040000041041040040000000000001041041041041040001040000000000001041041041000041041041000000000001041040040000040000000000001 0,iw 17317904 0x7f0003f8001fc0000000000 0x1020408102040810204081 0x1041041041041041040000041041041040041001040000041041000001000041001040001000041000000000000000041040000000001040001000040000000001041040001040000001000000000000000000041000000040041000000000000000001040000001000000000000 0]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z328 : Restricted.SubRefute s7 a0 10 := Restricted.jobWith s7 u328 [] (by decide +kernel) (xySound h328) ball_nil (by decide +kernel)
def z329 := mov s6 a0 z328 0x2d59ba4d8322b7a841 7
def z330 := mov s5 a0 z328 0xc3aedaaa8cb2e6e9360c7ae2a00440 12
def z331 := mov s4 a39 z74 0xb4eae8328478941 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z332 := close0 s4 (job0 a41 0xfffffffffffffff 8 [w41,w96,w5,w6,w7,w22,w23])
def z333 := mov s4 31388701 z332 0xb562b9ba4d82d8b7a841 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z334 := close0 s4 (job0 32471070 0xfffffffffffffff 8 [ew 30 262143 0x41041041041041,ew 30720 0x3ffc0000 0x186186186186186,ew 983040 0x3ffc0000000 0x618618618618618,ew 31457280 0xffffc0000000000 0x820820820820820,ew 2164738 0xfc0000fc003f 0x208208208208208,ew 4329476 0x3f000fc0000fc0 0x82082082082082,ew 8658952 258048 0xd34d34d34d34d34,ew 17317904 0xfc003f03f000000 0x41041041041041])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z335 := close0 s4 (job0 a2 0x3ffffffffffff 7 [w0,w1,w2,w3,w4,w19,w20])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z336 := close0 s4 (job0 a3 0x3ffffffffffff 7 [w0,w1,w89,ew 2099202 0xf83e0003e0 0,ew 4198404 0x1f0000007c00 0x421084210842,ew 8396808 0xf8000 0x294a5294a5294,ew 16793616 0x3e007c0000000 0x210842108421])
def z337 := mov s4 a4 z336 0xb558b9ba4d8b20b7a841 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z338 := close0 s4 (job0 33553408 0x3fffffffffffff 7 [w97,w77,w78,w79,w80,w91,w81])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z339 := close0 s4 (job0 0xf7bc0f 0xfffffffffffffff 7 [w42,w24,w8,w9,w10,w11,w26])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z340 := close0 s4 (job0 32537600 0xffffff 6 [w66,ew 32505856 0xfff000 0xcccccc,ew 2099200 61680 0,ew 4198400 983040 1118481,ew 8396800 0 0xaaaaaa,ew 16793600 0xf00f00 0])
def z341 := mov s4 33521664 z340 0x2d562e6e9362c82dea 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z342 := close0 s4 (job0 912411 0xffffffff 6 [w15,w12,w13,w14,w28,w29])
def z343 := mov s4 979997 z342 0x22b9ba4d82d8b7a841 7
def z344 := mov s4 a1 z192 0x745b1c3aedac68c9ba4d831eb00440 12
def z345 := mov s4 7576583 z4 0xb4eae8328478941 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z346 := close0 s4 (job0 0xb5ac0b 0x7ffffffff 6 [w83,w50,w30,w31,w32,w52])
def z347 := mov s4 0xd6b40d z346 0x2d58ae4d82d8b7a841 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z348 := close0 s4 (job0 0xf03c0f 0xffffffff 6 [w45,w37,w95,ew 2099202 0xff000f0 0,ew 4198404 0xf0000f00 286331153,ew 8396808 61440 0xaaaaaaaa])
def z349 := mov s4 0xf7800f z348 0x2d562e4d8b20b7a841 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z350 := close0 s4 (job0 0xf7bc00 0xfffffffff 6 [w53,w33,w34,w35,w36,w55])
def z351 := mov s4 20565011 z4 0x23a33c4584139eeab00a8128258020 12
def z352 := mov s4 22729749 z4 0x24df353b0403e2eb284a81162a0020 12
def z353 := mov s4 24140823 z5 0xb4eae8328478941 6
def z354 := mov s4 24870935 z5 0xacece8ae84509e1 6
def z355 := mov s4 24894464 z5 0xc388e5ceab0ad4ea29eb02ac488580 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z356 := close0 s4 (job0 27059225 0x7ffffffff 6 [ew 25 1023 0x42108421,ew 25600 0xffc00 0x84210842,w86,w87,ew 8658952 992 0x5ad6b5ad6,w88])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z357 := close0 s4 (job0 28339227 0xffffffff 6 [w15,w12,ew 28311552 0xff000000 0xcccccccc,ew 2099202 0xf0f00f0 0,ew 8396808 3840 0xaaaaaaaa,ew 16793616 0xf0f00000 286331153])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z358 := close0 s4 (job0 29196315 0x7ffffffff 6 [ew 27 32767 0x42108421,w43,w44,w92,w93,w94])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z359 := close0 s4 (job0 29223936 0x7ffffffff 6 [ew 27648 32767 0x42108421,w43,w44,w98,ew 8658944 0 0x56b5ad6b5,ew 17317888 0x7c1f07c00 0])
def z360 := mov s4 30438429 z358 0xb566e9360c7a841 6
def z361 := mov s4 31359005 z357 0xb566e9362b7a841 6
def z362 := mov s4 31388672 z359 0x2d58ae6e9360b62dea 7
def z363 := mov s4 31488030 z195 0x2b174db26456fc3aeda32cb10020 11
def z364 := mov s4 32440350 z195 0x2afc4ef2b468f83c20 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z365 := close0 s4 (job0 0xf03c00 65535 5 [ew 15360 255 13107,ew 0xf00000 65280 52428,ew 2099200 4080 0,ew 4198400 61440 4369,ew 8396800 0 43690])
def z366 := mov s4 0xf78000 z365 0xb558b9362c82dea 6
def z367 := mov s4 24117271 z10 0xb4eae13a8478941 6
def z368 := mov s4 24140800 z10 0xc4ed3ab9eea100a61160 8
def z369 := mov s4 24870912 z10 0xc4c937cd44a3c0fb3aaa89200 10
def z370 := mov s4 29196288 z365 0xc56d56ad8b9b64c82dea 8
def z371 := mov s4 30438400 z365 808395 2
def z372 := mov s4 743446 z16 0x2d3aba848ba047898458941 9
def z373 := mov s4 878618 z214 0x1d06c30ebb6909ba4d7ac20 9
def z374 := mov s4 946204 z214 0x745b17c58fc3aeda3040 8
def z375 := mov s4 7347207 z13 0xb4eaea118e8304478941 8
def z376 := mov s4 7569415 z13 0x26eb4d64aba8b89044509e1 9
def z377 := mov s4 7576576 z15 0xb4eae8328478941 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z378 := close0 s4 (job0 0xb5800b 0xfffff 5 [ew 11 4095 0,ew 360448 61440 209715,ew 0xb00000 983040 838860,ew 2162690 983280 69905,ew 8650760 3840 699050])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z379 := close0 s4 (job0 0xb5ac00 0xfffff 5 [w63,w38,w39,w40,w65])
def z380 := mov s4 0xd0340d z378 0x2d59360c7a841 5
def z381 := mov s4 0xd6b400 z379 0xb562b9360b62dea 6
def z382 := mov s4 19942419 z13 0x8ec4ea4a39ee02a0458020 9
def z383 := mov s4 a7 z15 0x8cf11612aea31e28100258020 10
def z384 := mov s4 20564992 z13 0x8e5cc2b539eb02b04a8680 9
def z385 := mov s4 a8 z15 0xc4ecea122e12a0458820 8
def z386 := mov s4 22708245 z13 0x937cf0403ecea022a8116010020 11
def z387 := mov s4 22729728 z13 0x9b9537ab0f03d6e802cb0aa8488580 12
def z388 := mov s4 26240025 z204 0xc0ef2a360d5aa63005c0 8
def z389 := mov s4 27033625 z204 0x90c2384b10b868d7ae63005c0 10
def z390 := mov s4 28114970 z214 0xabf13bca8f83c20 6
def z391 := mov s4 29388828 z214 0xb3dd36c98fc3aeda3040 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z392 := close0 s4 (job0 506895 0xffffffff 5 [w45,w37,w60,w61,w62,ew 270344 61440 0xaaaaaaaa])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z393 := close0 s4 (job0 0xe7380e 0x7ffffffff 5 [ew 14 32767 0,ew 14336 0xf8000 0xc6318c63,ew 458752 32505856 0x318c6318c,ew 0xe00000 0x7fe000000 0x421084210,ew 2164738 0x3e0f801f 4433514628,ew 4329476 0x7c1f003e0 0x42108421,ew 8658952 31744 0x6b5ad6b5a])
def z394 := mov s4 3244035 z23 0x61044aba8c809e408941 8
def z395 := mov s4 3247104 z23 0x184aba8c02a0478960 7
def z396 := mov s4 5248005 z23 753537346 3
def z397 := mov s4 5411840 z23 0x2ce12a84889e0 5
def z398 := mov s4 7347200 z25 0x8eb4ea4a3a0461141 7
def z399 := mov s4 7569408 z25 0x26eb4d64aba8b891e1 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z400 := close0 s4 (job0 0xb58000 255 4 [ew 360448 15 51,ew 0xb00000 240 204,ew 2162688 240 17,ew 8650752 0 170])
def z401 := mov s4 0xd03400 z400 0xb564d831ea 4
def z402 := mov s4 17843217 z23 0x8e53b0402984a0040 7
def z403 := mov s4 18382865 z23 0xc3a849a98478040 6
def z404 := mov s4 19922963 z25 0x8ec4ea4a3a0458020 7
def z405 := mov s4 20545536 z25 0x173c3aaba11e1 5
def z406 := mov s4 22020117 z25 0x8ec4ec4a3a0458820 7
def z407 := mov s4 22041600 z25 0x26e23b13b116e8128b61141 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z408 := close0 s4 (job0 29725 32767 4 [ew 29 511 4681,ew 29696 32256 28086,ew 4100 56 9362,ew 8200 448 18724,ew 16400 28672 4681])
def z409 := mov s4 30750 z235 0x9ba4d831eb00440 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z410 := close0 s4 (job0 506880 65535 4 [ew 15360 255 13107,ew 491520 65280 52428,ew 67584 240 17476,ew 135168 61440 4369,ew 270336 0 43690])
def z411 := mov s4 884763 z408 0x26e9360c7a841 5
def z412 := mov s4 983070 z235 572480 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z413 := close0 s4 (job0 844825 262143 4 [ew 25 63 37449,ew 25600 4032 74898,ew 819200 258048 149796,ew 270344 56 224694,w49])
def z414 := mov s4 0xe73800 z121 0x52ecabb6aba2a2b9360a7ad8a 10
def z415 := mov s4 27289626 z240 0x2d59ba4d8ac41 5
def z416 := mov s4 30277660 z240 0 0
def z417 := mov s4 3244032 z35 0x184aba8c811e2 5
def z418 := mov s4 5248000 z35 753537346 3
def z419 := mov s4 17825809 z35 0xc3a8461040 4
def z420 := mov s4 21525 z38 0x8b88a12a0458820 6
def z421 := mov s4 22550 z39 0x8ba047898458941 6
def z422 := mov s4 25625 z38 0x22e6354c2284a8116218820 9
def z423 := mov s4 26650 z39 0x22e8346478d8458d41 7
def z424 := mov s4 28700 z251 0x9ba4d83041 4
def z425 := mov s4 202758 z39 549947713 3
def z426 := mov s4 236544 z38 549947713 3
def z427 := mov s4 608274 z39 0x9c5ee2302a81161 6
def z428 := mov s4 622611 z38 0x9c44c7b0828100258020 8
def z429 := mov s4 675860 z39 0x53e6a73e2e2284a81162 8
def z430 := mov s4 720918 z39 0x7c66f0898450961 6
def z431 := mov s4 743424 z39 638410 2
def z432 := mov s4 811032 z251 0xba0198da1 4
def z433 := mov s4 819225 z38 0x2719304c7b0828116218820 9
def z434 := mov s4 851994 z251 0 0
def z435 := mov s4 917532 z39 0x2117c67093d8458d42 7
def z436 := mov s4 6494208 z39 754463402 3
def z437 := mov s4 19464210 z39 0x53e2ac458aabe6c2282a81161 10
def z438 := mov s4 20992020 z39 0xc3eca73e2e2284a81162 8
def z439 := mov s4 25190424 z251 0xc0ef20ba0198da1 6
def z440 := mov s4 25952280 z251 0x90c2384b1098ee1 6
def z441 := mov s4 27263002 z39 0xc46f0abd8458d41 6
def z442 := mov s4 29360156 z39 0xc46f0b3d8458d42 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z443 := close0 s4 (job0 28339200 32767 3 [w72,ew 28311552 32256 28086,ew 2099200 3640 0,ew 8396800 0 23405,ew 16793600 29120 0])
def z444 := mov s4 31358976 z443 0x2d59ba4d8adea 5
def z445 := mov s4 371723 z134 550997313 3
def z446 := mov s4 439309 z134 0x1708c24b6ad8b185e350441 9
def z447 := mov s4 0xb02c0b z266 0x1a3bcaada0e0d585e300540 9
def z448 := mov s4 0xd6800d z266 0x1a384af058ecda2e2178c0110540 11
def z449 := mov s4 20500 z50 0x8ba0461162 4
def z450 := mov s4 24600 z50 0x8ba0d61163 4
def z451 := mov s4 202752 z50 0 0
def z452 := mov s4 589842 z50 655757665 3
def z453 := mov s4 786456 z50 0x9c65061163 4
def z454 := mov s4 25165848 z50 0xc46f061163 4
def z455 := mov s4 13325 z140 0x24c6b06278d42 5
def z456 := mov s4 360459 z140 550997313 3
def z457 := mov s4 371712 z141 550997313 3
def z458 := mov s4 439296 z141 0x1708c02b905a17ac6160d41 9
def z459 := mov s4 9446409 z274 0xbca8d8356078d40 6
def z460 := mov s4 9732105 z274 0x84af0a346b78d40 6
def z461 := mov s4 0xb02c00 z273 0x1a3bcaad83561a0d41 7
def z462 := mov s4 0xd68000 z273 0x1a384823bc161b368b88de1 9
def z463 := mov s4 26240000 z273 0x90da3c4aed08e0da056170d41 10
def z464 := mov s4 27033600 z273 0x90da308e12c4161bb68b98de1 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z465 := close0 s4 (job0 0xa5280a 65535 2 [ew 10 255 0,ew 10240 3840 4369,ew 327680 0 26214,ew 0xa00000 61440 34952,ew 2164738 65295 8738,ew 8658952 240 56797])
def z466 := mov s4 0xc6300c z465 0xb562b9360b62c41 6
def z467 := mov s4 31488000 z151 0x52f0ebb6caaae6e9360a7ad8a 10
def z468 := mov s4 32440320 z151 0x6b94d7ab0fbbacdaae2a 8
def z469 := mov s4 0xe0380e z285 0x2b16c9915beeda32cb10020 9
def z470 := mov s4 0xe7000e z285 0xabef2b468f83c20 6
def z471 := mov s4 28141568 z158 0xabf13bca8f83d6a 6
def z472 := mov s4 30306304 z158 0x2cf74db253e2fc3aeda298a 9
def z473 := mov s4 5125 z53 322 1
def z474 := mov s4 9225 z53 449120354 3
def z475 := mov s4 17425 z53 0x1ca0298020040 5
def z476 := mov s4 98307 z53 0x831e208941 4
def z477 := mov s4 101376 z53 0x8300a78960 4
def z478 := mov s4 168960 z53 78154208 3
def z479 := mov s4 294921 z53 0x931e250862 4
def z480 := mov s4 557073 z53 0x2a607a98020040 6
def z481 := mov s4 9446400 z292 0xbca8d8356a 4
def z482 := mov s4 9732096 z292 0x84af0a35eb 4
def z483 := mov s4 337930 z167 550997313 3
def z484 := mov s4 405516 z167 0x5c23062e4c6b06b78d42 8
def z485 := mov s4 878592 z167 638410 2
def z486 := mov s4 946176 z167 0x26a8adeb9360a72d8a 7
def z487 := mov s4 3148803 z59 719982913 3
def z488 := mov s4 5406725 z59 0x59024b3a8b885e450441 8
def z489 := mov s4 6297606 z61 0x2d3ab98e13a0c78941 7
def z490 := mov s4 6488070 z61 0x26eb4d6eaae2e12c22509e1 9
private def h491 : List (Y stock989) := [y z331,y z332,y z333,y z334,y z335,y z336,y z337,y z338,y z339,y z340,y z341,y z342,y z343,y z344,y z345,y z346,y z347,y z348,y z349,y z350,y z351,y z352,y z353,y z354,y z355,y z356,y z357,y z358,y z359,y z360,y z361,y z362,y z363,y z364,y z365,y z366,y z367,y z368,y z369,y z370,y z371,y z372,y z373,y z374,y z375,y z376,y z377,y z378,y z379,y z380,y z381,y z382,y z383,y z384,y z385,y z386,y z387,y z388,y z389,y z390,y z391,y z392,y z393,y z394,y z395,y z396,y z397,y z398,y z399,y z400,y z401,y z402,y z403,y z404,y z405,y z406,y z407,y z408,y z409,y z410,y z411,y z412,y z413,y z414,y z415,y z416,y z417,y z418,y z419,y z420,y z421,y z422,y z423,y z424,y z425,y z426,y z427,y z428,y z429,y z430,y z431,y z432,y z433,y z434,y z435,y z436,y z437,y z438,y z439,y z440,y z441,y z442,y z443,y z444,y z445,y z446,y z447,y z448,y z449,y z450,y z451,y z452,y z453,y z454,y z455,y z456,y z457,y z458,y z459,y z460,y z461,y z462,y z463,y z464,y z465,y z466,y z467,y z468,y z469,y z470,y z471,y z472,y z473,y z474,y z475,y z476,y z477,y z478,y z479,y z480,y z481,y z482,y z483,y z484,y z485,y z486,y z487,y z488,y z489,y z490]
def u491 : Job := ⟨a0,23776271,0x7ffffffffffffffffffffff,0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0xa28a28a28a28a28a28a28a28a289e79e79e79e79e79e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69659659659659659659659659659659659649249249249249249249249249249249249249249248e38e38e38e38e38e38e38e38e38e38e38e38e28a28a2861860,10,xy h491,[iw 31 0xfffffff 0x1020408102040810204081 0x41000041000041000000041000041000041041000041000000001000000000041000000000040000001000000040000000000041000040000040001001000001041041001000000000001000040001001001000000001041040041000040001000001000000040000000000001040040000000000 0,iw 31744 0x1fffff0000000 0x60c183060c183060c18306 0x40040000000040041000040000000040040000040040040000040041040000040000040041040001001041000040040000000000001001040000041000000041041000041000000040000041000040001000000040040000000041001040040001000040000040000001000000000001000001000000000 0,iw 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x1001000000001000000001041000001001000001001001000001040000041001000001041001040000000000000000000041041041040001000000001041040040041000040040000001000040001000040040000001000001000041001001000040001000001000000040000000000040000040000000 0,iw 32505856 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x41041000041041041041000000000000000000000041041001041041000041000000000000001041041041041041041041040000000001041041040000000000000000000000040000000000000000000000000041040000000000000000000000000000000000000000041040000000001000000 0,iw 2164738 0x1fc0000003f800003f80 0x8102040810204081020408 0x40040040041041040001041040000000040041040041040001041000041040040040040041040001001040001000000040040041040040001000000041040001041000001040000001001041041000001040000000040001000000000000041040000040000040000001000001000000000000001000 0,iw 4329476 0xfe0007f000000001fc000 0x2040810204081020408102 0x1001001041041001041040001000000001041001041001040041040040001001001001041001000041040000041000001040001001001001001000000001041040040000001040000041040000041040001040000001000040000000000000001041040000001000000040000040000000000000040 0,iw 8658952 0xfe00000 0x54a952a54a952a54a952a54 0x41041000000000040041041001000000000000000000000000000000041001000000000000000041040000001041041041000001041041000000000000001041041040001041041040000000001041041040000001041000040001041000000000000000001041041000000001000000000000000000001 0,iw 17317904 0x7f0003f8001fc0000000000 0x1020408102040810204081 0x41041000041041001041040041000041000041000041041041041000001000041041000000000000040000000000000041000000000041000040000040000000000001041041041041040000000000000001041041041000000000000041000000000000000000000041041041000000001000000000000 0]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z491 : Restricted.SubRefute s4 a0 10 := Restricted.jobWith s4 u491 [] (by decide +kernel) (xySound h491) ball_nil (by decide +kernel)
def z492 := mov s3 a0 z491 0x313bcad1a42af5a820 7
def z493 := mov s2 a0 z491 0x74db2545905bf0ebb68cb2eaa10020 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z494 := close0 s1 (job0 a2 0x3ffffffffffff 8 [w0,w1,w2,ew 33793 0xf801f0001f 0,w3,w4,w20])
def z495 := mov s1 a3 z494 0x83f13bcad1ac28f5a820 8
def z496 := mov s1 a4 z494 0x8be1174db2545905bf0ebb6ccaae8a10020 14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z497 := close0 s1 (job0 a41 0xfffffffffffffff 8 [w41,w96,w5,w6,w21,w7,w23])
def z498 := mov s1 31388701 z497 0xb562b9ba4d82d8b7a841 8
def z499 := mov s1 32471070 z497 0x52ecac3aedaae8a8ae6e9360a7ad8a00440 14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z500 := close0 s1 (job0 a1 0x7ffffffff 7 [w82,w46,w16,w17,w18,w48])
def z501 := mov s1 29196315 z500 0x94e3274db2c4590bbaada31eb10020 12
def z502 := mov s1 30438429 z500 0xc4ef2b46905a820 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z503 := close0 s1 (job0 33553408 0x3fffffffffffff 7 [w97,w77,w78,w90,w79,w80,w81])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z504 := close0 s1 (job0 0xf7bc0f 0xfffffffffffffff 7 [w42,w24,w8,w9,w25,w10,w11])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z505 := close0 s1 (job0 a39 0xffffffffffff 7 [ew 23 4095 0x111111111111,ew 23552 0xfff000 0x222222222222,ew 753664 0xfff000000 0x444444444444,ew 24117248 0xfff000000000 0x888888888888,ew 1082369 0xf00f00f 0x888888888888,ew 2164738 0xf0000f00f0 0x444444444444,ew 4329476 0xf00f0000f00 0x222222222222,ew 17317904 0xf00f00f00000 0x111111111111])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z506 := close0 s1 (job0 912411 0xffffffff 6 [w15,w12,w13,w27,w14,w29])
def z507 := mov s1 979997 z506 0x22b9ba4d82d8b7a841 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z508 := close0 s1 (job0 0xf7bc00 0xfffffffff 6 [w53,w33,w34,w54,w35,w36])
def z509 := mov s1 28339227 z506 0x20fc4ef2ac28f5a820 7
def z510 := mov s1 31359005 z506 0x2537ca0f74db2c416fbbacda2e2a10020 13
def z511 := mov s1 31488030 z506 0x52f0ebb6caaae6e9360a7ad8a00440 12
def z512 := mov s1 32440350 z506 0x1ae535eac3eeeb36ab8a840 9
def z513 := mov s1 27675 z10 0x5b46bc0c8d9adc3a100378540 10
def z514 := mov s1 950301 z10 0x8cb1124a711b843a100378940 10
def z515 := mov s1 31457310 z10 0xb92d3ab86e10e8400de250020 10
def z516 := mov s1 743446 z16 0x2d3aba848ba047898458941 9
def z517 := mov s1 878618 z205 0x20d940436356c8adc308a61 9
def z518 := mov s1 946204 z205 617025122 3
def z519 := mov s1 7576576 z16 0 0
def z520 := mov s1 a7 z16 0x3169c58458540 5
def z521 := mov s1 a8 z16 0x2b6c562e810027818458940 9
def z522 := mov s1 26240025 z205 0x24dc0ef2a34436354c8a9c300a60 11
def z523 := mov s1 27033625 z205 0x1a393592c322cb8e8d7b1c300a60 11
def z524 := mov s1 28114970 z205 0x60a2c189acc464cb8ead831c308a61 12
def z525 := mov s1 29388828 z205 0xc0aecb464c70e62 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z526 := close0 s1 (job0 0xb5ac0b 0x7ffffffff 5 [w83,w50,w30,w31,w51,w32])
def z527 := mov s1 0xd6b40d z526 0x2d58ae4d82d8b7a841 7
def z528 := mov s1 0xe7380e z526 0x52ecabb6aba2a2b9360a7ad8a00440 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z529 := close0 s1 (job0 29223936 0x7ffffffff 5 [ew 27648 32767 0x42108421,w43,w44,ew 1082368 0xf801f 8867029256,w98,ew 17317888 0x7c1f07c00 0])
def z530 := mov s1 31388672 z529 0x2d58ae6e9360b62dea 7
def z531 := mov s1 32471040 z529 0x52ecac3aedaae8a8ae6e9360a7ad8a 12
def z532 := mov s1 25625 z25 0x5366a235ca8102300560 8
def z533 := mov s1 26650 z25 0x6d98c8d70e0408d61 7
def z534 := mov s1 819225 z25 0x911ee8102300560 6
def z535 := mov s1 917532 z25 0x9122e8102358441 6
def z536 := mov s1 27263002 z25 0xc4ee4aba0408d61 6
def z537 := mov s1 29360156 z25 0x313b92ce8102358441 7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z538 := close0 s1 (job0 0xb5ac00 0xfffff 4 [w63,w38,w39,w64,w40])
def z539 := mov s1 0xd6b400 z538 0xb562b9360b62dea 6
def z540 := mov s1 0xe73800 z538 0x52ecabb6aba2a2b9360a7ad8a 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z541 := close0 s1 (job0 0xffc00 0xffffff 4 [w66,w67,w68,w69,w70,w71])
def z542 := mov s1 32537600 z541 0x20fc4ef2b46b0a3d6a 7
def z543 := mov s1 33521664 z541 0x8be1174db2545905bf0ebb6ccaae8a 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z544 := close0 s1 (job0 506895 0xffffffff 4 [w45,w37,w60,ew 33793 0xf0f000f 0,w61,w62])
def z545 := mov s1 0xf03c0f z544 0x20fbcad1ac28f5a820 7
def z546 := mov s1 0xf7800f z544 0x8be116c9516416fbb6ccaae8a10020 12
def z547 := mov s1 24600 z35 440799330 3
def z548 := mov s1 786456 z35 0x9ba4461062 4
def z549 := mov s1 25165848 z35 0xc3ae461062 4
def z550 := mov s1 21525 z39 0x22e810027818458940 7
def z551 := mov s1 22550 z39 0x8ba047898458941 6
def z552 := mov s1 202758 z39 549947713 3
def z553 := mov s1 236544 z39 0 0
def z554 := mov s1 608274 z39 0x9c5ee2302a81161 6
def z555 := mov s1 622611 z39 0x9c58458540 4
def z556 := mov s1 675860 z39 0x53e6a73e2e2284a81162 8
def z557 := mov s1 720918 z39 0x7c66f0898450961 6
def z558 := mov s1 743424 z39 638410 2
def z559 := mov s1 3244035 z39 0x2b1a302b78540 5
def z560 := mov s1 3247104 z39 723137003 3
def z561 := mov s1 5248005 z39 0xb468c8316078940 6
def z562 := mov s1 5411840 z39 0x1917c6cc53e0ca296a 7
def z563 := mov s1 6494208 z39 754463402 3
def z564 := mov s1 7347200 z39 0x20fb46b0a3d6a 5
def z565 := mov s1 7569408 z39 0x8be11545905beccaae8a 8
def z566 := mov s1 17843217 z39 0xc468c7b88c81160 6
def z567 := mov s1 18382865 z39 0x1ecc468f53e6c2280a81160 9
def z568 := mov s1 19464210 z39 0x53e2ac458aabe6c2282a81161 10
def z569 := mov s1 19922963 z39 0x83f11ac28f0058450560 8
def z570 := mov s1 20545536 z39 0x8be0fc45905beaca2e6a 8
def z571 := mov s1 20992020 z39 0xc3eca73e2e2284a81162 8
def z572 := mov s1 22020117 z39 0x83f11b428f0098450960 8
def z573 := mov s1 22041600 z39 0x22f83f11b428f7296a 7
def z574 := mov s1 20500 z50 0x8ba0461162 4
def z575 := mov s1 202752 z50 0 0
def z576 := mov s1 589842 z50 655757665 3
def z577 := mov s1 3244032 z50 0xac590a31eb 4
def z578 := mov s1 5248000 z50 756695402 3
def z579 := mov s1 17825809 z50 0xc469061160 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z580 := close0 s1 (job0 912384 32767 2 [w72,w73,ew 33792 3591 0,ew 67584 56 9362,ew 540672 29120 0])
def z581 := mov s1 979968 z580 0x8ae6e9360b62dea 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z582 := close0 s1 (job0 9741321 65535 2 [ew 9 255 0,ew 9216 3840 4369,ew 294912 61440 8738,ew 9437184 0 52428,ew 1082369 65295 17476])
def z583 := mov s1 0xa5280a z582 0xabef2a3e0f5a820 6
def z584 := mov s1 0xc6300c z582 0xb3db253e2fbb68a62840 8
def z585 := mov s1 28339200 z580 0x83f13bcab0a3d6a 6
def z586 := mov s1 31358976 z580 0x2537ca0f74db2c416fbbacda2e2a 11
def z587 := mov s1 31488000 z580 0x52f0ebb6caaae6e9360a7ad8a 10
def z588 := mov s1 32440320 z580 0x6b94d7ab0fbbacdaae2a 8
def z589 := mov s1 371723 z284 0x20d9418d5b22b10d43089e1 9
def z590 := mov s1 439309 z284 616893922 3
def z591 := mov s1 0xb02c0b z284 0x936f2a8e8d6356c12e2350c22005e0 12
def z592 := mov s1 0xd6800d z284 0x24364a22bb6cca0d43009e0 9
def z593 := mov s1 0xe0380e z284 0xbb2d1a8a4c58d4378820 8
def z594 := mov s1 0xe7000e z284 0x4c8b1b11c643b8acdab20350c0278020 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z595 := close0 s1 (job0 27059200 0xfffff 2 [ew 25600 255 69905,w74,w75,ew 1082368 3855 279620,ew 17317888 0xff0f0 0])
def z596 := mov s1 28141568 z595 0xabf13bca8f83d6a 6
def z597 := mov s1 30306304 z595 0x2cf74db253e2fc3aeda298a 9
def z598 := mov s1 7175 z61 0x13001832627816270540 8
def z599 := mov s1 11275 z60 0x5b48d9adc30900378540 8
def z600 := mov s1 19475 z61 0x2472e04985e0 5
def z601 := mov s1 101379 z61 0x1619adc078540 5
def z602 := mov s1 168965 z61 0x9c44e8316078940 6
def z603 := mov s1 229383 z61 0x9c5c258540 4
def z604 := mov s1 337930 z303 0x20d9416d6346c8ac2350de1 9
def z605 := mov s1 371712 z301 0x836501b58d7b22358d42 8
def z606 := mov s1 405516 z303 0x9304350de2 4
def z607 := mov s1 425997 z60 0x24a647122e1100378940 8
def z608 := mov s1 439296 z301 0x9306278d42 4
def z609 := mov s1 574481 z61 518525280 3
def z610 := mov s1 642048 z61 0 0
def z611 := mov s1 688149 z61 0x22e2384b02a04989e0 7
def z612 := mov s1 709632 z61 0x22b9ba0b62dea 5
def z613 := mov s1 878592 z301 0x98e4d10d8d8322270d62 8
def z614 := mov s1 946176 z301 0x18a4c98dc2 4
def z615 := mov s1 3148803 z61 0xaae900ac0b72e61505e0 8
def z616 := mov s1 5406725 z61 0xb2e909ae2e12c02509e0 8
def z617 := mov s1 6297606 z61 0x2d3ab98e13a0c78941 7
def z618 := mov s1 6488070 z61 0x26eb4d6eaae2e12c22509e1 9
def z619 := mov s1 7340039 z61 0x83ed3ac28f005c250560 8
def z620 := mov s1 9446409 z303 0x24dbca8d1b58d0322350de0 9
def z621 := mov s1 9732105 z303 0x24d64aec8b28d1b00350de0 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z622 := close0 s1 (job0 9741312 255 1 [ew 9216 15 17,ew 294912 240 34,ew 9437184 0 204,ew 1082368 255 68])
def z623 := mov s1 0xa5000a z303 0x22cbc64dab20d1b02350de1 9
def z624 := mov s1 0xa52800 z622 0x2afbca8f83d6a 5
def z625 := mov s1 0xb02c00 z301 0x24dbcaa36368c10e2258d42 9
def z626 := mov s1 0xc0300c z303 0xbb2d19304350de2 6
def z627 := mov s1 0xc63000 z622 0x2cf6c94f8beeda298a 7
def z628 := mov s1 0xd68000 z301 0x24364a22bb6cca0de2 7
def z629 := mov s1 0xe0000e z60 0x264bcec4ab84400de250020 9
def z630 := mov s1 0xe03800 z301 0xbb2d193062a8d62 6
def z631 := mov s1 0xe70000 z301 0x131a21c642bb6cca8e02 8
def z632 := mov s1 18400256 z61 0x82f109b94ea2dea 6
def z633 := mov s1 18892818 z61 0x313ab88e7b82a81161 7
def z634 := mov s1 19482624 z61 0x9b973c2d4e7aeaa 6
def z635 := mov s1 19942400 z61 0x20fc4eb0a3d6a 5
def z636 := mov s1 21626900 z61 0x74df353b0ab3e2e2284a81162 10
def z637 := mov s1 21647360 z61 0x26e54deec2acf5ba0a8ad8a 9
def z638 := mov s1 22708224 z61 0x7ce0f74f105becea2e2a 8
def z639 := mov s1 23068694 z61 0x30bb3aaa2384b0aa04989e1 9
def z640 := mov s1 23091200 z61 0x52f0eb2aab9ba0a7ad8a 8
def z641 := mov s1 23789568 z61 0x539eac3eceaae2a 6
def z642 := mov s1 26240000 z301 0x68e4dc4ae310d8da322270d42 10
def z643 := mov s1 27033600 z301 0x10d92c0a22bb68c98de2 8
def z644 := mov s1 28114944 z301 0x1828b1a2c4642bb6ac98e02 9
def z645 := mov s1 29388800 z301 0x60a22c32f118a4cb0dc2 8
private def h646 : List (Y stock765) := [y z494,y z495,y z496,y z497,y z498,y z499,y z500,y z501,y z502,y z503,y z504,y z505,y z506,y z507,y z508,y z509,y z510,y z511,y z512,y z513,y z514,y z515,y z516,y z517,y z518,y z519,y z520,y z521,y z522,y z523,y z524,y z525,y z526,y z527,y z528,y z529,y z530,y z531,y z532,y z533,y z534,y z535,y z536,y z537,y z538,y z539,y z540,y z541,y z542,y z543,y z544,y z545,y z546,y z547,y z548,y z549,y z550,y z551,y z552,y z553,y z554,y z555,y z556,y z557,y z558,y z559,y z560,y z561,y z562,y z563,y z564,y z565,y z566,y z567,y z568,y z569,y z570,y z571,y z572,y z573,y z574,y z575,y z576,y z577,y z578,y z579,y z580,y z581,y z582,y z583,y z584,y z585,y z586,y z587,y z588,y z589,y z590,y z591,y z592,y z593,y z594,y z595,y z596,y z597,y z598,y z599,y z600,y z601,y z602,y z603,y z604,y z605,y z606,y z607,y z608,y z609,y z610,y z611,y z612,y z613,y z614,y z615,y z616,y z617,y z618,y z619,y z620,y z621,y z622,y z623,y z624,y z625,y z626,y z627,y z628,y z629,y z630,y z631,y z632,y z633,y z634,y z635,y z636,y z637,y z638,y z639,y z640,y z641,y z642,y z643,y z644,y z645]
def u646 : Job := ⟨a0,23776271,0x7ffffffffffffffffffffff,0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a289e79e79e79e79e79e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69a69a69a69a69a59659659659659659659659249249249249249249249249249238e38e38e38a28a28a2861861861,10,xy h646,[iw 31 0xfffffff 0x1020408102040810204081 0x41041041001040041001041001040041001000000000001041001001000040000000000041040000000001041040000041001040040040001000000041041001001000000040000000000000041041041000000000041040000000000000040000000000000001000000040000000000000 0,iw 31744 0x1fffff0000000 0x60c183060c183060c18306 0x1040040041001000000040041000000040040041001000000040000040000040000000000001001000001001000000000040041000001001041040040000000040040040000000041001000040000000041041000000000000001040001000000041001001000000000000040000001000 0,iw 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x40001001040000040040001040001040000001040040040000000000000000000001041000000040040000040040000000041000001041040040001001000040000000000000041040040040001000000041000041000000000040001040000000040040040040000000001000000000040 0,iw 32505856 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x1041041041041041041041041000000000001040000000000041000001041000000000000000000000001041041041041001040001000040000000041041000000000000000000001041001040000000041000000001000000001 0,iw 1082369 0xfe0007f000007f 0x20408102040810204081020 0x41000041040041001040041040041001040000001040001040000000001001000000000041001040000001040001040000000001041000040001000000040000001041001001040041040000000001000041040040040001000041000000001041040001040000000000000001040000000 0,iw 2164738 0x1fc0000003f800003f80 0x8102040810204081020408 0x40041000001041000001000001041000001041000001001001040041041000001000000040040001001000001001001040041000001041040000041000001040000001000000001041040000000000040040041001001000040040041040001000001000001000040000001000001000000 0,iw 4329476 0xfe0007f000000001fc000 0x2040810204081020408102 0x1041000000000041041000000000041041041000000040040001040000041000041040001040000040040000040041001040041000000001041041000000001040000041000000041040000000000001001001041000040001001041001000040000040000040001000000040000040000 0,iw 17317904 0x7f0003f8001fc0000000000 0x1020408102040810204081 0x41041041041041041041041040000000001041041041040041000001041041040000001041000001040040000000000000041041041040000000041000000001041000001041000000000000001041000000000040000000000000001000001000000000000000 0]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x646_0 : (u646.roots.take 1).all (Restricted.closeWith u646 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x646_1 : ((u646.roots.drop 1).take 1).all (Restricted.closeWith u646 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x646_2 : ((u646.roots.drop 2).take 1).all (Restricted.closeWith u646 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x646_3 : ((u646.roots.drop 3).take 1).all (Restricted.closeWith u646 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem x646_4 : (u646.roots.drop 4).all (Restricted.closeWith u646 []) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z646 : Restricted.SubRefute s1 a0 10 := Restricted.jobWith s1 u646 [] (by decide +kernel) (xySound h646) ball_nil (all_first u646.roots (Restricted.closeWith u646 []) 1 x646_0 (all_next u646.roots (Restricted.closeWith u646 []) 1 1 x646_1 (all_next u646.roots (Restricted.closeWith u646 []) 2 1 x646_2 (all_next u646.roots (Restricted.closeWith u646 []) 3 1 x646_3 x646_4))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z647 := close0 s0 (job0 a1 0x7ffffffff 8 [w82,w46,w16,w17,w18,w47])
def u648 : Job := ⟨a2,707599,0x3ffffffffffff,32,32,9,[(0xf781e,9)],[w0,w1,w2,w84,w3,w4,w19]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z648 : Restricted.SubRefute s0 a2 9 := Restricted.jobWith s0 u648 [] (by decide +kernel) (gc z647 ball_nil) ball_nil (by decide +kernel)
def z649 := mov s0 a3 z648 0x83f13bcad1ac28f5a820 8
def z650 := mov s0 a4 z648 0x8be1174db2545905bf0ebb6ccaae8a10020 14
def z651 := mov s0 a39 z74 0xac68c7af02985c0 6
def z652 := mov s0 29196315 z647 0x94e3274db2c4590bbaada31eb10020 12
def u653 : Job := ⟨a41,19450891,0xfffffffffffffff,32,32,9,[(29196315,9)],[w41,w85,w5,w6,w21,w7,w22]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z653 : Restricted.SubRefute s0 a41 9 := Restricted.jobWith s0 u653 [] (by decide +kernel) (gc z652 ball_nil) ball_nil (by decide +kernel)
def z654 := mov s0 31388701 z653 0xb562b9ba4d82d8b7a841 8
def z655 := mov s0 32471070 z653 0x52ecac3aedaae8a8ae6e9360a7ad8a00440 14
def z656 := mov s0 30438429 z647 0xc4ef2b46905a820 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z657 := close0 s0 (job0 912411 0xffffffff 7 [w15,w12,w13,w27,w14,w28])
def z658 := mov s0 979997 z657 0x22b9ba4d82d8b7a841 7
def z659 := mov s0 28339227 z657 0x20fc4ef2ac28f5a820 7
def z660 := mov s0 31359005 z657 0x2537ca0f74db2c416fbbacda2e2a10020 13
def z661 := mov s0 31488030 z657 0x52f0ebb6caaae6e9360a7ad8a00440 12
def z662 := mov s0 32440350 z657 0x1ae535eac3eeeb36ab8a840 9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z663 := close0 s0 (job0 0xf7bc0f 0xfffffffffffffff 7 [w42,w24,w8,w9,w25,w10,w11,w26])
def z664 := mov s0 878618 z90 551128513 3
def z665 := mov s0 946204 z90 0x1708c06192dab62e6370441 9
def z666 := mov s0 26240025 z90 0xc0ef2a360d5aa63005c0 8
def z667 := mov s0 27033625 z90 0x90c2384b10b868d7ae63005c0 10
def z668 := mov s0 28114970 z90 0x6c301bb6ab98dc1 6
def z669 := mov s0 29388828 z90 0x170c06ebb406192dab62e6370441 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z670 := close0 s0 (job0 31775 2097151 6 [ew 31 4095 299593,ew 31744 2093056 1797558,w56,w57,w58,w59])
def z671 := mov s0 0xf801f z670 0x18b9ba4d8b20b7a841 7
def z672 := mov s0 32505887 z670 0x14b62b0ebb6ccaae8a00440 9
def z673 := mov s0 777239 z5 0x6444cac68c7af02985c0 8
def z674 := mov s0 0xf7bc00 z99 0 0
def z675 := mov s0 20565011 z4 0x88982c46ac7ae82985c0 8
def z676 := mov s0 22729749 z4 0x608027c70c53c20832ca5aa62a05c0 12
def z677 := mov s0 23812118 z4 0x78140c3e0cb2a62706a0 8
def z678 := mov s0 24140823 z5 0xa8575b059012c01a314b7ab0270660 12
def z679 := mov s0 24870935 z5 0x52e90b2a2b129c2c0660 8
def z680 := mov s0 23575 z10 0x5b04b0ae8c7af02985c0 8
def z681 := mov s0 27675 z10 0x5b46b0ae8d7af03985c0 8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z682 := close0 s0 (job0 29725 32767 5 [ew 29 511 4681,ew 29696 32256 28086,ew 1025 3591 0,ew 4100 56 9362,ew 8200 448 18724])
def z683 := mov s0 30750 z682 370720 2
def z684 := mov s0 753687 z10 0x7c69053c400aa62c05c0 8
def z685 := mov s0 884763 z682 0x26e9360c7a841 5
def z686 := mov s0 950301 z10 0x8c811a49f153c6012b03989c0 10
def z687 := mov s0 983070 z682 0x18a9ba4d8b20a10020 7
def z688 := mov s0 24117271 z10 0x53ecaabc4a0aa6270700 8
def z689 := mov s0 28311579 z682 0x18ac3aedab28a00440 7
def z690 := mov s0 30408733 z682 0x62b0ebb6cca2840 6
def z691 := mov s0 31457310 z10 0x53ef4b2aaf1804ac0e6270020 10
def z692 := mov s0 642067 z13 515474880 3
def z693 := mov s0 709653 z13 0x22f53c208298a5aa61105c0 9
def z694 := mov s0 743446 z15 550078913 3
def z695 := mov s0 7576576 z16 0 0
def z696 := mov s0 19942419 z13 0x20bc06b0a2c0152dea70660 9
def z697 := mov s0 a7 z15 0x88b11a8a8c7ac02985c0 8
def z698 := mov s0 a8 z15 0xc0ad1a320c5aa62005c0 8
def z699 := mov s0 22708245 z13 0x16182f10b068b8a9c110660 9
def z700 := mov s0 23091222 z13 0x14fc02caabe0a62a6070440 9
def z701 := mov s0 23789590 z13 0x501ea5ab0fb02ab8a9c098440 10
def z702 := mov s0 0xb5ac0b z393 0x8d2146c9f16416fbb54cb2eaa10020 12
def z703 := mov s0 0xd6b40d z393 0x214bcad17c2af5a820 7
def z704 := mov s0 0xe7380e z393 0 0
def z705 := mov s0 21525 z25 0x14c8304a5aa62005c0 7
def z706 := mov s0 22550 z25 82154457537 4
def z707 := mov s0 25625 z25 0x14d8346a5aa63005c0 7
def z708 := mov s0 26650 z25 0x1b60d98dc1 4
def z709 := mov s0 28700 z112 0x13062931ac98dc2 6
def z710 := mov s0 608274 z23 0x1829b1428296270020 7
def z711 := mov s0 622611 z25 0x7ac0b985c0 4
def z712 := mov s0 675860 z23 0x5026a70a20 4
def z713 := mov s0 720918 z25 0x8ac4b70a61 4
def z714 := mov s0 819225 z25 0x250585e11ae63005c0 7
def z715 := mov s0 851994 z112 0x8342d98dc1 4
def z716 := mov s0 917532 z25 0x161942211ae6370441 7
def z717 := mov s0 17843217 z23 0x60b0ca09c0 4
def z718 := mov s0 18382865 z23 0x250b00a326a789c0 7
def z719 := mov s0 19464210 z23 0x12982c02ac9aa0270020 8
def z720 := mov s0 19922963 z25 0x58601c2eb0a040b70660 8
def z721 := mov s0 20992020 z23 0x5030a70ac0 4
def z722 := mov s0 22020117 z25 0x82f01b428b12dc200660 8
def z723 := mov s0 26214425 z112 0xc0ef2a340d98dc0 6
def z724 := mov s0 27263002 z25 0x161c2ef0a846b98dc1 7
def z725 := mov s0 29360156 z25 0x5870bbc2c11ae6370441 8
def z726 := mov s0 0xf7800 z410 638410 2
def z727 := mov s0 29196288 z410 0x8be0f6cb116416fbb6aca2e6a 10
def z728 := mov s0 30438400 z410 0x24f8be0fc4af1b428f7296a 9
def z729 := mov s0 0xb5ac00 z121 0 0
def z730 := mov s0 0xd6b400 z121 0xb562b9360b62dea 6
def z731 := mov s0 0xe73800 z121 0x52ecabb6aba2a2b9360a7ad8a 10
def z732 := mov s0 506895 z242 0x5b14cbb6aaa32cb9360c7ae2a00440 12
def z733 := mov s0 0xf03c0f z242 0x2d55b24d8322b7a841 7
def z734 := mov s0 0xf7800f z242 0 0
def z735 := mov s0 20500 z35 450 1
def z736 := mov s0 24600 z35 449251426 3
def z737 := mov s0 589842 z35 0x98a0c089c1 4
def z738 := mov s0 786456 z35 0x98a4c70862 4
def z739 := mov s0 17825809 z35 0xc0a8c009c0 4
def z740 := mov s0 25165848 z35 0xc0aec70862 4
def z741 := mov s0 202758 z39 549947713 3
def z742 := mov s0 236544 z39 0 0
def z743 := mov s0 743424 z38 550078913 3
def z744 := mov s0 3244035 z39 0x2b1a302b78540 5
def z745 := mov s0 3247104 z39 723137003 3
def z746 := mov s0 5248005 z39 0xb468c8316078940 6
def z747 := mov s0 5411840 z39 0x1917c6cc53e0ca296a 7
def z748 := mov s0 6494208 z39 754463402 3
def z749 := mov s0 7347200 z39 0x20fb46b0a3d6a 5
def z750 := mov s0 7569408 z39 0x8be11545905beccaae8a 8
def z751 := mov s0 20545536 z38 0x22260822c4561ab28b989e1 9
def z752 := mov s0 22041600 z38 0x88982c46cc08a0ca056170941 10
def z753 := mov s0 202752 z50 0 0
def z754 := mov s0 3244032 z50 0xac590a31eb 4
def z755 := mov s0 5248000 z50 756695402 3
def z756 := mov s0 878592 z141 551128513 3
def z757 := mov s0 946176 z141 0x2019c2416862b70d81 7
def z758 := mov s0 26240000 z141 0x90da3c4aed08e0da056170d41 10
def z759 := mov s0 27033600 z141 0x90da308e12c4161bb68b98de1 10
def z760 := mov s0 28114944 z141 0x80561185b0c36eba8e61 8
def z761 := mov s0 29388800 z141 0x301bc241686cb70d81 7
def z762 := mov s0 9741321 z465 0x852f27c2af5a820 6
def z763 := mov s0 0xa5280a z465 0 0
def z764 := mov s0 0xc6300c z465 0xb562b9360b62c41 6
def z765 := mov s0 371723 z285 0x6c170bb690b2e4d7ae2a00440 10
def z766 := mov s0 439309 z285 0x5322fbb68cb2840 6
def z767 := mov s0 0xb02c0b z285 0x2d59362b7a841 5
def z768 := mov s0 0xd6800d z285 0 0
def z769 := mov s0 0xe0380e z285 0x2b16c9915beeda32cb10020 9
def z770 := mov s0 0xe7000e z285 0xabef2b468f83c20 6
def z771 := mov s0 608256 z53 0x18200a6c5020a70960 7
def z772 := mov s0 675840 z53 0x1401026a889c0 5
def z773 := mov s0 17843200 z53 0x60b0ca09c0 4
def z774 := mov s0 18382848 z53 0x18200940c328a989e0 7
def z775 := mov s0 19464192 z53 0x180c32aa98a00 5
def z776 := mov s0 20992000 z53 0x1401030ab09c0 5
def z777 := mov s0 7175 z61 0x13001832627816270540 8
def z778 := mov s0 11275 z61 0x1b401836637816370540 8
def z779 := mov s0 19475 z60 0xadeb985c0 4
def z780 := mov s0 101379 z61 0x1619adc078540 5
def z781 := mov s0 168965 z61 0x9c44e8316078940 6
def z782 := mov s0 229383 z61 0x9c5c258540 4
def z783 := mov s0 337930 z167 550997313 3
def z784 := mov s0 371712 z167 0 0
def z785 := mov s0 405516 z167 0x5c23062e4c6b06b78d42 8
def z786 := mov s0 425997 z61 0x2129c23010d6370940 7
def z787 := mov s0 439296 z167 0x22b9360b62dea 5
def z788 := mov s0 574481 z59 0x5866b785c0 4
def z789 := mov s0 688149 z60 0x7814f8804a989c0 6
def z790 := mov s0 3148803 z61 0xaae900ac0b72e61505e0 8
def z791 := mov s0 5406725 z61 0xb2e909ae2e12c02509e0 8
def z792 := mov s0 6297606 z61 0x2d3ab98e13a0c78941 7
def z793 := mov s0 6488070 z61 0x26eb4d6eaae2e12c22509e1 9
def z794 := mov s0 7340039 z61 0x83ed3ac28f005c250560 8
def z795 := mov s0 9446409 z167 0xbca8d8356078d40 6
def z796 := mov s0 9732105 z167 0x84af0a346b78d40 6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def z797 := close0 s0 (job0 9741312 255 1 [ew 9216 15 17,ew 294912 240 34,ew 9437184 0 204,ew 1082368 255 68,ew 8658944 0 187])
def z798 := mov s0 0xa5000a z167 0x1706c2ebab46b78d41 7
def z799 := mov s0 0xa52800 z797 0x2afbca8f83d6a 5
def z800 := mov s0 0xb02c00 z167 0x20fbcab0a3d6a 5
def z801 := mov s0 0xc0300c z167 0x170baed062e4c6b06b78d42 9
def z802 := mov s0 0xc63000 z797 0x2cf6c94f8beeda298a 7
def z803 := mov s0 0xd68000 z167 0x7ca0f6caf05becda2e2a 8
def z804 := mov s0 0xe0000e z61 0x9c2f3b42af10d6370941 8
def z805 := mov s0 0xe03800 z167 0x52eedb2aab9360a7ad8a 8
def z806 := mov s0 0xe70000 z167 0x535eabbecdaae2a 6
private def h807 : List (Y stock509) := [y z648,y z649,y z650,y z651,y z653,y z654,y z655,y z647,y z652,y z656,y z657,y z658,y z659,y z660,y z661,y z662,y z663,y z664,y z665,y z666,y z667,y z668,y z669,y z670,y z671,y z672,y z673,y z674,y z675,y z676,y z677,y z678,y z679,y z680,y z681,y z682,y z683,y z684,y z685,y z686,y z687,y z688,y z689,y z690,y z691,y z692,y z693,y z694,y z695,y z696,y z697,y z698,y z699,y z700,y z701,y z702,y z703,y z704,y z705,y z706,y z707,y z708,y z709,y z710,y z711,y z712,y z713,y z714,y z715,y z716,y z717,y z718,y z719,y z720,y z721,y z722,y z723,y z724,y z725,y z726,y z727,y z728,y z729,y z730,y z731,y z732,y z733,y z734,y z735,y z736,y z737,y z738,y z739,y z740,y z741,y z742,y z743,y z744,y z745,y z746,y z747,y z748,y z749,y z750,y z751,y z752,y z753,y z754,y z755,y z756,y z757,y z758,y z759,y z760,y z761,y z762,y z763,y z764,y z765,y z766,y z767,y z768,y z769,y z770,y z771,y z772,y z773,y z774,y z775,y z776,y z777,y z778,y z779,y z780,y z781,y z782,y z783,y z784,y z785,y z786,y z787,y z788,y z789,y z790,y z791,y z792,y z793,y z794,y z795,y z796,y z797,y z798,y z799,y z800,y z801,y z802,y z803,y z804,y z805,y z806]
def u807 : Job := ⟨a0,23776271,0x7ffffffffffffffffffffff,0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a289e79e79e79e79e79e79e79e79e79a69a69a69a69a69a69a69a69a69659659659659659659659659659659659659659659659249249249249249249249249249249249249238e38e38e38e38e38e38e38e28a28a28a2861860820820820,10,xy h807,[iw 31 0xfffffff 0x1020408102040810204081 0x41001040041001000000000000001000040000000000041041041000000000000001041041041041041041041001001040000000000000001041041040000000000000000000000000000000000000000000001000000000000000000000000000000040000000000000000000000000000000000000000 0,iw 31744 0x1fffff0000000 0x60c183060c183060c18306 0x40041000000040040041001001000040000040000000001040000040040000000000041000000040001040000000040000041041000040000000001001041040041040041041001000000000000001001001000000001041041041040000001000000000041000041000000040040000001000000001000 0,iw 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x1040001040000001040040040000000000000001041040001000001001000000001000040001000040001000040000000041000041001000000040001041041040001000000000001041041000000040040040000001041040000001041040040000000040041000040000001001000040000000000040 0,iw 32505856 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x1041041041041041041000000041000000041000000000001040001000000000000001041000041041000040000000040000000000000041041041041041041000000000000000041040000001041041041040000000001001040000001040000000041000040000000001 0,iw 1082369 0xfe0007f000007f 0x20408102040810204081020 0x41040041001040000001040000000001001000000000041000041041000000041001040001040001000000040000001001040041041000001000000041040001001000041001040041040040040001040000000040001000001000001000000001000000000001040001040041000000000041000000000 0,iw 2164738 0x1fc0000003f800003f80 0x8102040810204081020408 0x1041000001041000001001041041000001000000040041040000040040040041001041001000040000001040000000041040041000000040040001001041000041040040040001001001001000001040000001000040000040000040000000040000000001001041000000040040040000040000000 0,iw 4329476 0xfe0007f000000001fc000 0x2040810204081020408102 0x41041041000000040040000041000041040001041001000001001001040041040040040001000000001040000041041040000000001001000041000041041001040001040041000000040000001040000040001000001000001000000001000000000041040040000001001001000001000000 0,iw 8658952 0xfe00000 0x54a952a54a952a54a952a54 0x41041041040000000041041001041041041000000000000000000000001041041041041041041041001001001000000000000000000041041041000001041040000041000001041041041041040000040000040000041041041001000000000000000000000000000000000040000 0]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z807 : Restricted.SubRefute s0 a0 10 := Restricted.jobWith s0 u807 [] (by decide +kernel) (xySound h807) ball_nil (by decide +kernel)
def z808 := mov s9 a41 z334 0x8d21474db27c5905bf0ebb54cb2eaa10020 14
def z809 := mov s9 31388701 z334 0x85313bcad17c2af5a820 8
def z810 := mov s9 32471070 z334 0 0
def z811 := mov s9 a2 z178 0x5b14cc3aedaaa8cb2e6e9360c7ae2a00440 14
def z812 := mov s9 a3 z178 0xb556c9ba4d8322b7a841 8
def z813 := mov s9 a4 z178 0 0
def z814 := mov s9 0xf7bc0f z663 0 0
def z815 := mov s9 a39 z505 0 0
def z816 := mov s9 912411 z195 0x1d06c170c3aeda42cb9ba4d7ae2a00440 13
def z817 := mov s9 979997 z195 0x14c8bf0ebb68cb2840 7
def z818 := mov s9 a1 z192 0x745b1c3aedac68c9ba4d831eb00440 12
def z819 := mov s9 0xf7bc00 z99 0 0
def z820 := mov s9 28339227 z195 0xb566e9362b7a841 6
def z821 := mov s9 29196315 z192 0 0
def z822 := mov s9 30438429 z192 0xb566e9360c7a841 6
def z823 := mov s9 31359005 z195 0 0
def z824 := mov s9 31488030 z195 0x2b174db26456fc3aeda32cb10020 11
def z825 := mov s9 32440350 z195 0x2afc4ef2b468f83c20 7
def z826 := mov s9 743446 z16 0x2d3aba848ba047898458941 9
def z827 := mov s9 878618 z214 0x1d06c30ebb6909ba4d7ac20 9
def z828 := mov s9 946204 z214 0x745b17c58fc3aeda3040 8
def z829 := mov s9 7576576 z16 0 0
def z830 := mov s9 a7 z16 0x3169c58458540 5
def z831 := mov s9 a8 z16 0x2b6c562e810027818458940 9
def z832 := mov s9 26240025 z214 652817898 3
def z833 := mov s9 27033625 z214 0 0
def z834 := mov s9 28114970 z214 0xabf13bca8f83c20 6
def z835 := mov s9 29388828 z214 0xb3dd36c98fc3aeda3040 8
def z836 := mov s9 0xb5ac0b z393 0x8d2146c9f16416fbb54cb2eaa10020 12
def z837 := mov s9 0xd6b40d z393 0x214bcad17c2af5a820 7
def z838 := mov s9 0xe7380e z393 0 0
def z839 := mov s9 29725 z235 0x26e9360c7a841 5
def z840 := mov s9 30750 z235 0x9ba4d831eb00440 6
def z841 := mov s9 884763 z235 0 0
def z842 := mov s9 983070 z235 572480 2
def z843 := mov s9 28311579 z235 0x83f13bcab0a3c20 6
def z844 := mov s9 30408733 z235 0x20fc4ef2b428f10020 7
def z845 := mov s9 844825 z240 0x1cf6bf0ebb6cf9ba4d8a840 9
def z846 := mov s9 0xb5ac00 z121 0 0
def z847 := mov s9 0xd6b400 z121 0xb562b9360b62dea 6
def z848 := mov s9 0xe73800 z121 0x52ecabb6aba2a2b9360a7ad8a 10
def z849 := mov s9 27289626 z240 0x2d59ba4d8ac41 5
def z850 := mov s9 30277660 z240 0 0
def z851 := mov s9 0xffc00 z125 0 0
def z852 := mov s9 32537600 z125 0x20fc4ef2b46b0a3d6a 7
def z853 := mov s9 33521664 z125 0x8be1174db2545905bf0ebb6ccaae8a 12
def z854 := mov s9 506895 z242 0x5b14cbb6aaa32cb9360c7ae2a00440 12
def z855 := mov s9 0xf03c0f z242 0x2d55b24d8322b7a841 7
def z856 := mov s9 0xf7800f z242 0 0
def z857 := mov s9 21525 z39 0x22e810027818458940 7
def z858 := mov s9 22550 z39 0x8ba047898458941 6
def z859 := mov s9 25625 z39 0x8ba0d190037818458d40 8
def z860 := mov s9 26650 z39 0x22e8346478d8458d41 7
def z861 := mov s9 28700 z251 0x9ba4d83041 4
def z862 := mov s9 202758 z39 549947713 3
def z863 := mov s9 236544 z39 0 0
def z864 := mov s9 608274 z39 0x9c5ee2302a81161 6
def z865 := mov s9 622611 z39 0x9c58458540 4
def z866 := mov s9 675860 z39 0x53e6a73e2e2284a81162 8
def z867 := mov s9 720918 z39 0x7c66f0898450961 6
def z868 := mov s9 743424 z39 638410 2
def z869 := mov s9 811032 z251 0xba0198da1 4
def z870 := mov s9 819225 z39 0x2719418458d40 5
def z871 := mov s9 851994 z251 0 0
def z872 := mov s9 917532 z39 0x2117c67093d8458d42 7
def z873 := mov s9 3244035 z39 0x2b1a302b78540 5
def z874 := mov s9 3247104 z39 723137003 3
def z875 := mov s9 5248005 z39 0xb468c8316078940 6
def z876 := mov s9 5411840 z39 0x1917c6cc53e0ca296a 7
def z877 := mov s9 6494208 z39 754463402 3
def z878 := mov s9 7347200 z39 0x20fb46b0a3d6a 5
def z879 := mov s9 7569408 z39 0x8be11545905beccaae8a 8
def z880 := mov s9 17843217 z39 0xc468c7b88c81160 6
def z881 := mov s9 18382865 z39 0x1ecc468f53e6c2280a81160 9
def z882 := mov s9 19464210 z39 0x53e2ac458aabe6c2282a81161 10
def z883 := mov s9 19922963 z39 0x83f11ac28f0058450560 8
def z884 := mov s9 20545536 z39 0x8be0fc45905beaca2e6a 8
def z885 := mov s9 20992020 z39 0xc3eca73e2e2284a81162 8
def z886 := mov s9 22020117 z39 0x83f11b428f0098450960 8
def z887 := mov s9 22041600 z39 0x22f83f11b428f7296a 7
def z888 := mov s9 25190424 z251 0xc0ef20ba0198da1 6
def z889 := mov s9 25952280 z251 0x90c2384b1098ee1 6
def z890 := mov s9 26214425 z251 0xc4ef2a4020 4
def z891 := mov s9 27263002 z39 0xc46f0abd8458d41 6
def z892 := mov s9 29360156 z39 0xc46f0b3d8458d42 6
def z893 := mov s9 20500 z50 0x8ba0461162 4
def z894 := mov s9 24600 z50 0x8ba0d61163 4
def z895 := mov s9 202752 z50 0 0
def z896 := mov s9 589842 z50 655757665 3
def z897 := mov s9 786456 z50 0x9c65061163 4
def z898 := mov s9 3244032 z50 0xac590a31eb 4
def z899 := mov s9 5248000 z50 756695402 3
def z900 := mov s9 17825809 z50 0xc469061160 4
def z901 := mov s9 25165848 z50 0xc46f061163 4
def z902 := mov s9 912384 z151 0 0
def z903 := mov s9 979968 z151 0x8ae6e9360b62dea 6
def z904 := mov s9 9741321 z465 0x852f27c2af5a820 6
def z905 := mov s9 0xa5280a z465 0 0
def z906 := mov s9 0xc6300c z465 0xb562b9360b62c41 6
def z907 := mov s9 28339200 z151 0x83f13bcab0a3d6a 6
def z908 := mov s9 31358976 z151 0x2537ca0f74db2c416fbbacda2e2a 11
def z909 := mov s9 31488000 z151 0x52f0ebb6caaae6e9360a7ad8a 10
def z910 := mov s9 32440320 z151 0x6b94d7ab0fbbacdaae2a 8
def z911 := mov s9 371723 z285 0x6c170bb690b2e4d7ae2a00440 10
def z912 := mov s9 439309 z285 0x5322fbb68cb2840 6
def z913 := mov s9 0xb02c0b z285 0x2d59362b7a841 5
def z914 := mov s9 0xd6800d z285 0 0
def z915 := mov s9 0xe0380e z285 0x2b16c9915beeda32cb10020 9
def z916 := mov s9 0xe7000e z285 0xabef2b468f83c20 6
def z917 := mov s9 27059200 z158 0 0
def z918 := mov s9 28141568 z158 0xabf13bca8f83d6a 6
def z919 := mov s9 30306304 z158 0x2cf74db253e2fc3aeda298a 9
def z920 := mov s9 7175 z61 0x13001832627816270540 8
def z921 := mov s9 11275 z61 0x1b401836637816370540 8
def z922 := mov s9 19475 z61 0x2472e04985e0 5
def z923 := mov s9 101379 z61 0x1619adc078540 5
def z924 := mov s9 168965 z61 0x9c44e8316078940 6
def z925 := mov s9 229383 z61 0x9c5c258540 4
def z926 := mov s9 337930 z167 550997313 3
def z927 := mov s9 371712 z167 0 0
def z928 := mov s9 405516 z167 0x5c23062e4c6b06b78d42 8
def z929 := mov s9 425997 z61 0x2129c23010d6370940 7
def z930 := mov s9 439296 z167 0x22b9360b62dea 5
def z931 := mov s9 574481 z61 518525280 3
def z932 := mov s9 642048 z61 0 0
def z933 := mov s9 688149 z61 0x22e2384b02a04989e0 7
def z934 := mov s9 709632 z61 0x22b9ba0b62dea 5
def z935 := mov s9 878592 z167 638410 2
def z936 := mov s9 946176 z167 0x26a8adeb9360a72d8a 7
def z937 := mov s9 3148803 z61 0xaae900ac0b72e61505e0 8
def z938 := mov s9 5406725 z61 0xb2e909ae2e12c02509e0 8
def z939 := mov s9 6297606 z61 0x2d3ab98e13a0c78941 7
def z940 := mov s9 6488070 z61 0x26eb4d6eaae2e12c22509e1 9
def z941 := mov s9 7340039 z61 0x83ed3ac28f005c250560 8
def z942 := mov s9 9446409 z167 0xbca8d8356078d40 6
def z943 := mov s9 9732105 z167 0x84af0a346b78d40 6
def z944 := mov s9 9741312 z797 0 0
def z945 := mov s9 0xa5000a z167 0x1706c2ebab46b78d41 7
def z946 := mov s9 0xa52800 z797 0x2afbca8f83d6a 5
def z947 := mov s9 0xb02c00 z167 0x20fbcab0a3d6a 5
def z948 := mov s9 0xc0300c z167 0x170baed062e4c6b06b78d42 9
def z949 := mov s9 0xc63000 z797 0x2cf6c94f8beeda298a 7
def z950 := mov s9 0xd68000 z167 0x7ca0f6caf05becda2e2a 8
def z951 := mov s9 0xe0000e z61 0x9c2f3b42af10d6370941 8
def z952 := mov s9 0xe03800 z167 0x52eedb2aab9360a7ad8a 8
def z953 := mov s9 0xe70000 z167 0x535eabbecdaae2a 6
def z954 := mov s9 18400256 z61 0x82f109b94ea2dea 6
def z955 := mov s9 18892818 z61 0x313ab88e7b82a81161 7
def z956 := mov s9 19482624 z61 0x9b973c2d4e7aeaa 6
def z957 := mov s9 19942400 z61 0x20fc4eb0a3d6a 5
def z958 := mov s9 21626900 z61 0x74df353b0ab3e2e2284a81162 10
def z959 := mov s9 21647360 z61 0x26e54deec2acf5ba0a8ad8a 9
def z960 := mov s9 22708224 z61 0x7ce0f74f105becea2e2a 8
def z961 := mov s9 23068694 z61 0x30bb3aaa2384b0aa04989e1 9
def z962 := mov s9 23091200 z61 0x52f0eb2aab9ba0a7ad8a 8
def z963 := mov s9 23789568 z61 0x539eac3eceaae2a 6
def z964 := mov s9 26240000 z167 0x24f83f12bc28f7296a 7
def z965 := mov s9 27033600 z167 0x20f6cb105beeda2e6a 7
def z966 := mov s9 28114944 z167 0x1eac3eedaae6a 5
def z967 := mov s9 29388800 z167 0x1aac36eab2deb9360a72d8a 9
private def h968 : List (Y stock1023) := [y z808,y z809,y z810,y z811,y z812,y z813,y z814,y z815,y z816,y z817,y z818,y z819,y z820,y z821,y z822,y z823,y z824,y z825,y z826,y z827,y z828,y z829,y z830,y z831,y z832,y z833,y z834,y z835,y z836,y z837,y z838,y z839,y z840,y z841,y z842,y z843,y z844,y z845,y z846,y z847,y z848,y z849,y z850,y z851,y z852,y z853,y z854,y z855,y z856,y z857,y z858,y z859,y z860,y z861,y z862,y z863,y z864,y z865,y z866,y z867,y z868,y z869,y z870,y z871,y z872,y z873,y z874,y z875,y z876,y z877,y z878,y z879,y z880,y z881,y z882,y z883,y z884,y z885,y z886,y z887,y z888,y z889,y z890,y z891,y z892,y z893,y z894,y z895,y z896,y z897,y z898,y z899,y z900,y z901,y z902,y z903,y z904,y z905,y z906,y z907,y z908,y z909,y z910,y z911,y z912,y z913,y z914,y z915,y z916,y z917,y z918,y z919,y z920,y z921,y z922,y z923,y z924,y z925,y z926,y z927,y z928,y z929,y z930,y z931,y z932,y z933,y z934,y z935,y z936,y z937,y z938,y z939,y z940,y z941,y z942,y z943,y z944,y z945,y z946,y z947,y z948,y z949,y z950,y z951,y z952,y z953,y z954,y z955,y z956,y z957,y z958,y z959,y z960,y z961,y z962,y z963,y z964,y z965,y z966,y z967]
def u968 : Job := ⟨a0,23776271,0x7ffffffffffffffffffffff,0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,0xa28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a289e79e79e79e79e79e79e79e79e79e79e79e79e79e69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a69a59659659659659659659659659649249249249249249248e38e38e38e38e38a28a28a1861,10,xy h968,[iw 31 0xfffffff 0x1020408102040810204081 0x41041041001040041001041001040041001000000000001041001001000040000000000041040000000001041040000041000041000040000000000040001000000041041001000000001000000040000000000000041040001041000000000000000000000000040000000000000040000000000000000 0,iw 31744 0x1fffff0000000 0x60c183060c183060c18306 0x1040040041001000000040041000000040040041001000000040000040000040000000000001001000001001000000000041001041000001041040001001041040040000000041041000040040000000000001000040001000000001041040000000001040001000000040040040000000000040000000 0,iw 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x40001001040000040040001040001040000001040040040000000000000000000001041000000040040000040040000000041040000001041041001041040040001001000040000000000000000000041041040040001000040000001040001040000040001040000000001001001000000000001000000 0,iw 32505856 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x1041041041041041041041041000000000001040000000000041000000041041040000000000000000000000000000001041041041041041041041040001000040000000040001041040000000000000001041000000000001041000000040000 0,iw 1082369 0xfe0007f000007f 0x20408102040810204081020 0x41000041040041001040041040041001040000001040001040000000001001000000000041001040000001040001040000040000041041041040041000040001000000040000001040041041001001041001000000000001041000000001001001000041000000001041041000000001000000000001000 0,iw 2164738 0x1fc0000003f800003f80 0x8102040810204081020408 0x40041000001041000001000001041000001041000001001001040041041000001000000040040001001000001001001040041040040001041001041041040000041000001040001001040001000000040040040000000001000040041000000040040040041040001000000041000000040000000000040 0,iw 4329476 0xfe0007f000000001fc000 0x2040810204081020408102 0x1041000000000041041000000000041041041000000040040001040000041000041040001040000040040000040041001041001041001000041041000001041041000000001040041040000041000001040000000000000040001040040040000001001041001000040000000041000001000000000001 0,iw 8658952 0xfe00000 0x54a952a54a952a54a952a54 0x41041041041041000000000000000000041041040001041040000000041041001000000000000000000000000000001041001040040000000041041041041041041041040000001041041041000001040000000000000000000000000000000000000041040001000000000000000040000000000 0,iw 17317904 0x7f0003f8001fc0000000000 0x1020408102040810204081 0x41041041041041041041041040000000001041041041040041000001041041040000001041000000041000040000000000000000000000041041041040000000000000041000000001041000000001041000000000001041000000000040000000000000040000001000000000 0]⟩
def bs968 : List (List Nat) := [stock1020, stock1017, stock1013, stock1005, stock989, stock957, stock893, stock765, stock509]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem z968 : Restricted.SubRefute s9 a0 10 := Restricted.jobWith s9 u968 bs968 (by decide +kernel) (xySound h968) (gc z171 (gc z328 (gc z329 (gc z330 (gc z491 (gc z492 (gc z493 (gc z646 (gc z807 ball_nil))))))))) (by decide +kernel)
end PEqualNP.Outside.V_meta_124005__k12.Grid

namespace PEqualNP.Outside.V_meta_124005__k12
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
inductive Sol (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol m T q (insert (a ^^^ m) S) → Sol m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S →
      Sol m T q (insert (op d a b) S) → Sol m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) (ih (by omega) (Set.insert_subset_insert hs))
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => x.testBit i) hn
  simp only [Nat.testBit_and] at h ⊢
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases ha : a.testBit i <;> cases hm : m.testBit i <;> cases hn' : n.testBit i <;> simp_all
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (Nat.le_succ _) subset_rfl
    have go : Sol m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def twoRow (i j : Fin 5) : List Bool :=
  PEqualNP.Represents.oneEach i j
def twoGoal (i j : Fin 5) : Bool :=
  Nat.testBit 23776879 (5 * i.val + j.val)

def mask : ℕ := 33554431
def target : ℕ := 23776879
def rawP : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def initial : Set ℕ := insert 0 (insert mask {x | x ∈ rawP})
lemma mz_lt : mask < 2 ^ (25) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rows_match :
    (List.range (25)).all (fun k => !(mask).testBit k ||
      (List.finRange 5).any fun i => (List.finRange 5).any fun j =>
        (rawP.map (fun x => x.testBit k) == twoRow i j) &&
        (target.testBit k == twoGoal i j)) = true := by
  decide +kernel
lemma ex_getD_eq (gates : List Gate) (o : ℕ) (hD : FanInTwo ⟨gates, o⟩)
    (hf : ∀ i j : Fin 5, Circuit.eval ⟨gates, o⟩ (twoRow i j) = twoGoal i j) :
    (ex (mask) gates (rawP.map (· &&& mask))).getD o 0 = (target &&& mask) := by
  let init : List ℕ := rawP.map (· &&& mask)
  have hinit_sub : ∀ x ∈ init, x &&& mask = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hsub : ∀ x ∈ ex (mask) gates init, x &&& mask = x := ex_sub (mask) hinit_sub
  have hsub' := getD_mem (S := {x | x &&& mask = x}) hsub (by simp only [Set.mem_ofPred_eq, Nat.zero_and]) o
  apply Nat.eq_of_testBit_eq; intro k
  have e1 := congrArg (fun x => x.testBit k) hsub'
  simp only [Nat.testBit_and] at e1
  rw [← e1]
  change (((ex (mask) gates init).getD o 0).testBit k && (mask).testBit k) = (target &&& mask).testBit k
  rw [Nat.testBit_and]
  cases hk : (mask).testBit k with
  | false => simp only [Bool.and_false]
  | true =>
    simp only [Bool.and_true]
    have hk_lt : k < 25 := by
      by_contra hge
      have hle : 25 ≤ k := Nat.le_of_not_lt hge
      have hf0 : (mask).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le mz_lt (Nat.pow_le_pow_right (by omega) hle))
      rw [hf0] at hk
      exact Bool.noConfusion hk
    have hm := List.all_eq_true.1 rows_match k (List.mem_range.2 hk_lt)
    simp only [hk, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨i, _, j, _, hrow, htg⟩ := hm
    have hinit_bits : init.map (fun x => x.testBit k) = twoRow i j := by
      rw [← hrow]
      simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [← getD_map, ex_bit (mask) hk gates init hD, hinit_bits]
    have h := hf i j
    change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (twoRow i j)).getD o false = twoGoal i j at h
    rw [h, ← htg]

theorem bridge (D : Circuit) (hD : FanInTwo D)
    (hf : PEqualNP.Represents.Represents twoGoal D) :
    Sol mask target D.size initial := by
  obtain ⟨gates, o⟩ := D
  refine ex_sol mask gates (rawP.map (· &&& mask)) initial ?_ (Or.inl rfl)
    (Or.inr (Or.inl rfl)) hD ⟨o, ?_⟩
  · have masks_fixed : rawP.map (· &&& mask) = rawP := by decide +kernel
    rw [masks_fixed]
    exact fun _ hx => Or.inr (Or.inr hx)
  · exact (ex_getD_eq gates o hD hf).trans (by decide +kernel)

lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
inductive Cone (m T : ℕ) : ℕ → Finset ℕ → Prop
  | stop : Cone m T 0 {T}
  | un {k a : ℕ} {U : Finset ℕ} : a ^^^ m ∉ U → Cone m T k (insert (a ^^^ m) U) → Cone m T (k+1) (insert a U)
  | bi {k a b : ℕ} {d : Bool} {U : Finset ℕ} : op d a b ∉ U → Cone m T k (insert (op d a b) U) → Cone m T (k+1) (insert a (insert b U))
lemma Sol.cone {m T q : ℕ} {S : Set ℕ} (h : Sol m T q S) :
    ∃ k ≤ q, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Cone m T k S0 := by
  induction h with
  | @done q S h => exact ⟨0, Nat.zero_le q, {T}, by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, Nat.succ_le_succ hk, insert a (S1.erase (a ^^^ m)), ?_, .un (Finset.notMem_erase _ _) (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h2).resolve_left h1
    · exact ⟨k, Nat.le_succ_of_le hk, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb _ ih =>
    obtain ⟨k, hk, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, Nat.le_succ_of_le hk, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, Nat.succ_le_succ hk, insert a (insert b (S1.erase (op d a b))), ?_, .bi (Finset.notMem_erase _ _) (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h2).resolve_left h1
    · exact ⟨k, Nat.le_succ_of_le hk, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def constant (r x : ℕ) : Prop := x &&& r = 0 ∨ x &&& r = r
instance (r x : ℕ) : Decidable (constant r x) := by unfold constant; infer_instance
def mass (r : ℕ) (S : Finset ℕ) := (S.filter (constant r)).card
lemma massIns (r a : ℕ) (S : Finset ℕ) :
    mass r (insert a S) = mass r S + (if constant r a ∧ a ∉ S then 1 else 0) := by
  by_cases ha : constant r a <;> by_cases hs : a ∈ S <;> simp [mass,Finset.filter_insert,ha,hs]
def ambient (r : ℕ) (S : Finset ℕ) : Set ℕ := {x | x = 0 ∨ x = r ∨ ∃ a ∈ S, a &&& r = x}
lemma basal (r : ℕ) (S : Finset ℕ) (a : ℕ) (ha : a ∈ S) : a &&& r ∈ ambient r S :=
  Or.inr (Or.inr ⟨a,ha,rfl⟩)
lemma move {r z : ℕ} {S U : Finset ℕ} {W : Set ℕ}
    (hU : U ⊆ S) (hs : ambient r S ⊆ W) (hz : z &&& r ∈ W) : ambient r (insert z U) ⊆ W := by
  rintro x (h | h | ⟨a, ha, rfl⟩)
  · exact hs (Or.inl h)
  · exact hs (Or.inr (Or.inl h))
  · rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hz
    · exact hs (basal _ _ _ (hU ha))
lemma op_mask (d : Bool) (a b r : ℕ) : op d a b &&& r = op d (a &&& r) (b &&& r) := by
  cases d
  · simp [op,Nat.and_assoc,Nat.and_left_comm,Nat.and_comm]
  · exact Nat.and_or_distrib_right _ _ _
lemma Cone.restrict {m T r k : ℕ} {S : Finset ℕ} (h : Cone m T k S) (hr : r &&& m = r)
    (hT : ¬ constant r T) :
    ∃ q, q + mass r S ≤ k ∧ Sol r (T &&& r) q (ambient r S) := by
  induction h with
  | stop => exact ⟨0,by simp [mass,hT],.done (basal _ _ _ (Finset.mem_singleton_self _))⟩
  | @un k a U hf _ ih =>
    obtain ⟨q,hq,sol⟩ := ih
    have ha := basal r (insert a U) a (Finset.mem_insert_self ..)
    have hi := and_neg hr a
    have hc : constant r a → constant r (a ^^^ m) := by
      unfold constant; rw [hi]; rintro (h | h) <;> simp [h]
    refine ⟨q+1, ?_, .un ha (sol.mono le_rfl (move (Finset.subset_insert ..) (Set.subset_insert ..) ?_))⟩
    · simp only [massIns] at hq ⊢
      by_cases h : constant r a <;> simp [h, hf, *] at hq ⊢ <;> split_ifs at * <;> omega
    · rw [hi]; exact Set.mem_insert _ _
  | @bi k a b d U hf _ ih =>
    obtain ⟨q,hq,sol⟩ := ih
    let S := insert a (insert b U)
    have ha := basal r S a (Finset.mem_insert_self ..)
    have hb := basal r S b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have hu : U ⊆ S := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
    have hz := op_mask d a b r
    by_cases simple : constant r a ∨ constant r b
    · have hh : constant r a → constant r b → constant r (op d a b) := by
        unfold constant; rw [hz]; rintro (h | h) (h' | h') <;> cases d <;> simp [op,h,h']
      refine ⟨q, ?_, sol.mono le_rfl (move hu subset_rfl ?_)⟩
      · simp only [massIns] at hq ⊢
        by_cases h : constant r a <;> by_cases h' : constant r b <;>
          simp [h, h', hf, *] at hq ⊢ <;> split_ifs at * <;> omega
      · rw [hz]
        have aa : (a &&& r) &&& r = a &&& r := by rw [Nat.and_assoc,Nat.and_self]
        have bb : (b &&& r) &&& r = b &&& r := by rw [Nat.and_assoc,Nat.and_self]
        have absorb (x : ℕ) : (x &&& r) ||| r = r := by
          apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_or,Nat.testBit_and]
          cases x.testBit k <;> cases r.testBit k <;> rfl
        rcases simple with (h | h) | (h | h) <;> cases d <;>
          simp only [op, h, Bool.cond_true, Bool.cond_false, Nat.and_zero,Nat.zero_and,Nat.or_zero,Nat.zero_or,Nat.and_comm r,aa,bb,Nat.or_comm r,absorb] <;>
          first | exact ha | exact hb | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    · push_neg at simple
      refine ⟨q+1, ?_, .bi (d:=d) ha hb (sol.mono le_rfl (move hu (Set.subset_insert ..) ?_))⟩
      · simp only [massIns] at hq ⊢
        simp [simple.1,simple.2] <;> split_ifs at hq <;> omega
      · rw [hz]; exact Set.mem_insert _ _
lemma Cone.sol {m T k : ℕ} {S : Finset ℕ} (h : Cone m T k S) : Sol m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (Finset.mem_coe.2 (Finset.mem_singleton_self T))
  | @un k a U _ _ ih =>
    refine .un (a := a) (Finset.mem_coe.2 (Finset.mem_insert_self a U)) (ih.mono le_rfl ?_)
    intro x hx
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
  | @bi k a b d U _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (Finset.mem_coe.2 (Finset.mem_insert_self a _))
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self b U))) (ih.mono le_rfl ?_)
    intro x hx
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))

lemma Sol.equalBits {m T k i j : ℕ} {S : Set ℕ} (h : Sol m T k S) (hm : m.testBit i = m.testBit j)
    (hs : ∀ x ∈ S, x.testBit i = x.testBit j) : T.testBit i = T.testBit j := by
  induction h with
  | done ht => exact hs _ ht
  | @un _ _ a ha _ ih =>
    apply ih
    rintro x (rfl | hx)
    · simp [Nat.testBit_xor,hm,hs a ha]
    · exact hs _ hx
  | @bi _ _ d a b ha hb _ ih =>
    apply ih
    rintro x (rfl | hx)
    · cases d <;> simp [op,hs a ha,hs b hb]
    · exact hs _ hx

inductive Regular (m T : ℕ) : ℕ → Finset ℕ → Prop
  | stop : Regular m T 0 {T}
  | un {k a : ℕ} {U : Finset ℕ} : a ^^^ m ∉ insert a U → a ^^^ m ≠ 0 → a ^^^ m ≠ m →
      Regular m T k (insert (a ^^^ m) U) → Regular m T (k+1) (insert a U)
  | bi {k a b : ℕ} {d : Bool} {U : Finset ℕ} : a ≠ b → op d a b ∉ insert a (insert b U) → op d a b ≠ 0 → op d a b ≠ m →
      Regular m T k (insert (op d a b) U) → Regular m T (k+1) (insert a (insert b U))
lemma Regular.cone {m T k S} (h : Regular m T k S) : Cone m T k S := by
  induction h with
  | stop => exact .stop
  | un h _ _ _ ih => exact .un (fun hx => h (Finset.mem_insert_of_mem hx)) ih
  | bi _ h _ _ _ ih => exact .bi (fun hx => h (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))) ih
lemma Sol.usedCone {m T q : ℕ} {S : Set ℕ} (h : Sol m T q S)
    (h0 : 0 ∈ S) (hm : m ∈ S) (hbound : ∀ x ∈ S, x &&& m = x) (hT0 : T ≠ 0) (hTm : T ≠ m) :
    ∃ k ≤ q, ∃ L : Finset ℕ, (∀ x ∈ L, x ∈ S ∧ x ≠ 0 ∧ x ≠ m) ∧ Regular m T k L := by
  induction h with
  | @done q S ht => exact ⟨0,by omega,{T},by simpa using And.intro ht (And.intro hT0 hTm),.stop⟩
  | @un q S a ha _ ih =>
    let z := a ^^^ m
    have zb : z &&& m = z := by rw [and_neg (Nat.and_self m),hbound a ha]
    obtain ⟨k,hk,L,hl,reg⟩ := ih (Set.mem_insert_of_mem _ h0) (Set.mem_insert_of_mem _ hm) (by
      rintro x (rfl | hx)
      · exact zb
      · exact hbound _ hx)
    by_cases small : ∀ x ∈ L, x ∈ S
    · exact ⟨k, by omega, L, fun x hx => ⟨small x hx,(hl x hx).2⟩,reg⟩
    push Not at small
    obtain ⟨x,hx,hxs⟩ := small
    have hxe : x = z := ((hl x hx).1).resolve_right hxs
    subst x
    have hup : ∀ x ∈ L.erase z, x ∈ S ∧ x ≠ 0 ∧ x ≠ m := by
      intro y hy
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
      exact ⟨((hl y hy).1).resolve_left hne,(hl y hy).2⟩
    have ha0 : a ≠ 0 := by rintro rfl; apply hxs; simpa [z] using hm
    have ham : a ≠ m := by rintro rfl; apply hxs; simpa [z] using h0
    refine ⟨k+1,by omega,insert a (L.erase z),?_,.un ?_ (hl z hx).2.1 (hl z hx).2.2 (by simpa [z,Finset.insert_erase hx] using reg)⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨ha,ha0,ham⟩
      · exact hup y hy
    · intro h
      rcases Finset.mem_insert.mp h with e | e
      · exact hxs (by change _ ∈ S; rw [show z = a from e]; exact ha)
      · exact Finset.notMem_erase _ _ e
  | @bi q S d a b ha hb _ ih =>
    let z := op d a b
    have zb : z &&& m = z := by rw [op_mask,hbound a ha,hbound b hb]
    obtain ⟨k,hk,L,hl,reg⟩ := ih (Set.mem_insert_of_mem _ h0) (Set.mem_insert_of_mem _ hm) (by
      rintro x (rfl | hx)
      · exact zb
      · exact hbound _ hx)
    by_cases small : ∀ x ∈ L, x ∈ S
    · exact ⟨k, by omega, L, fun x hx => ⟨small x hx,(hl x hx).2⟩,reg⟩
    push Not at small
    obtain ⟨x,hx,hxs⟩ := small
    have hxe : x = z := ((hl x hx).1).resolve_right hxs
    subst x
    have hup : ∀ x ∈ L.erase z, x ∈ S ∧ x ≠ 0 ∧ x ≠ m := by
      intro y hy
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
      exact ⟨((hl y hy).1).resolve_left hne,(hl y hy).2⟩
    have absorb (x : ℕ) (hs : x ∈ S) : x ||| m = m := by
      apply Nat.eq_of_testBit_eq; intro k
      have e := congrArg (fun n => n.testBit k) (hbound _ hs)
      simp only [Nat.testBit_and] at e
      simp only [Nat.testBit_or]
      cases hx : x.testBit k <;> cases hm : m.testBit k <;> simp_all
    have hznot : z ∉ S := hxs
    have hab : a ≠ b := by rintro rfl; exact hznot (by simpa [z,op_self] using ha)
    have ha0 : a ≠ 0 := by rintro rfl; apply hznot; cases d <;> simp [z,op, *]
    have hb0 : b ≠ 0 := by rintro rfl; apply hznot; cases d <;> simp [z,op, *]
    have ham : a ≠ m := by intro eq; subst a; apply hznot; cases d <;> simp [z,op,Nat.and_comm m,Nat.or_comm m,hbound _ hb,absorb _ hb, *]
    have hbm : b ≠ m := by intro eq; subst b; apply hznot; cases d <;> simp [z,op,hbound _ ha,absorb _ ha, *]
    refine ⟨k+1,by omega,insert a (insert b (L.erase z)),?_,.bi (d := d) hab ?_ (hl z hx).2.1 (hl z hx).2.2 (by simpa [z,Finset.insert_erase hx] using reg)⟩
    · intro y hy
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | rfl | hy
      · exact ⟨ha,ha0,ham⟩
      · exact ⟨hb,hb0,hbm⟩
      · exact hup y hy
    · intro h
      simp only [Finset.mem_insert] at h
      rcases h with e | e | e
      · exact hxs (by change _ ∈ S; rw [show z = a from e]; exact ha)
      · exact hxs (by rw [show z = b from e]; exact hb)
      · exact Finset.notMem_erase _ _ e
def gather (p : List ℕ) (x : ℕ) : ℕ := p.foldr (fun i acc => Nat.bit (x.testBit i) acc) 0
lemma gather_xor (p : List ℕ) (x y : ℕ) : gather p (x ^^^ y) = gather p x ^^^ gather p y := by
  induction p with
  | nil => simp [gather]
  | cons a p ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [gather, Nat.testBit_xor]
    | succ i =>
      have h := congrArg (fun w => w.testBit i) ih
      simpa only [gather, List.foldr_cons, Nat.testBit_xor, Nat.testBit_bit_succ] using h
lemma gather_op (p : List ℕ) (d : Bool) (x y : ℕ) : gather p (op d x y) = op d (gather p x) (gather p y) := by
  induction p with
  | nil => cases d <;> simp [gather, op]
  | cons a p ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => cases d <;> simp [gather, op, Nat.testBit_and, Nat.testBit_or]
    | succ i =>
      have h := congrArg (fun w => w.testBit i) ih
      cases d <;> simpa only [gather, op, Bool.cond_false, Bool.cond_true, List.foldr_cons, Nat.testBit_and, Nat.testBit_or, Nat.testBit_bit_succ] using h
lemma Sol.gather {m T q : ℕ} {S : Set ℕ} (hs : Sol m T q S) (p : List ℕ) :
    Sol (gather p m) (gather p T) q (gather p '' S) := by
  induction hs with
  | done ht => exact .done ⟨_,ht,rfl⟩
  | un ha _ ih =>
    rw [Set.image_insert_eq, gather_xor] at ih
    exact .un ⟨_,ha,rfl⟩ ih
  | bi ha hb _ ih =>
    rw [Set.image_insert_eq, gather_op] at ih
    exact .bi ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩ ih

def posMask (p : List ℕ) : ℕ := p.foldr (fun i s => (2^i) ||| s) 0
lemma posMask_mem {i : ℕ} {p : List ℕ} : (posMask p).testBit i = true → i ∈ p := by
  induction p with
  | nil => simp [posMask]
  | cons a p ih =>
    intro h
    simp only [posMask,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (Or.inl (by simpa [eq_comm] using h))
    · exact List.mem_cons_of_mem _ (ih h)
lemma gather_eq_bits {p : List ℕ} {a b : ℕ} (h : gather p a = gather p b) :
    ∀ i ∈ p, a.testBit i = b.testBit i := by
  induction p with
  | nil => simp
  | cons c p ih =>
    intro i hi
    obtain rfl | hi := List.mem_cons.mp hi
    · have e := congrArg (fun w => w.testBit 0) h
      simpa [gather] using e
    · apply ih ?_ i hi
      apply Nat.eq_of_testBit_eq
      intro j
      have e := congrArg (fun w => w.testBit (j+1)) h
      simpa only [gather,List.foldr_cons,Nat.testBit_bit_succ] using e
lemma gather_inj {p : List ℕ} {m a b : ℕ} (hc : m &&& posMask p = m) (ha : a &&& m = a)
    (hb : b &&& m = b) (he : gather p a = gather p b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : m.testBit i = true
  · have e := congrArg (fun w => w.testBit i) hc
    have hbit : (posMask p).testBit i = true := by simpa [Nat.testBit_and,hi] using e
    exact gather_eq_bits he i (posMask_mem hbit)
  · have e1 := congrArg (fun w => w.testBit i) ha
    have e2 := congrArg (fun w => w.testBit i) hb
    simp [Nat.testBit_and,hi] at e1 e2
    exact e1.trans e2.symm
lemma gather_zero (p : List ℕ) : gather p 0 = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih => simpa [gather,Nat.bit] using congrArg (fun x : ℕ => 2*x) ih
lemma Regular.gather {m T k : ℕ} {S : Finset ℕ} (h : Regular m T k S) (p : List ℕ)
    (hc : m &&& posMask p = m) (hb : ∀ w ∈ S, w &&& m = w) :
    Regular (PEqualNP.Outside.V_meta_124005__k12.gather p m) (PEqualNP.Outside.V_meta_124005__k12.gather p T) k (S.image (PEqualNP.Outside.V_meta_124005__k12.gather p)) := by
  have hz (x : ℕ) (hx : x &&& m = x) (hx0 : x ≠ 0) : PEqualNP.Outside.V_meta_124005__k12.gather p x ≠ 0 := by
    intro eq
    apply hx0
    apply gather_inj hc hx (Nat.zero_and m)
    simpa [gather_zero] using eq
  have hm (x : ℕ) (hx : x &&& m = x) (hxm : x ≠ m) : PEqualNP.Outside.V_meta_124005__k12.gather p x ≠ PEqualNP.Outside.V_meta_124005__k12.gather p m :=
    fun e => hxm (gather_inj hc hx (Nat.and_self m) e)
  have noimg (x : ℕ) (U : Finset ℕ) (hx : x &&& m = x) (hU : ∀ z ∈ U, z &&& m = z)
      (h : x ∉ U) : PEqualNP.Outside.V_meta_124005__k12.gather p x ∉ U.image (PEqualNP.Outside.V_meta_124005__k12.gather p) := by
    rintro hw
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hw
    exact h (gather_inj hc (hU _ hz) hx he ▸ hz)
  induction h with
  | stop => simpa using (Regular.stop (m := PEqualNP.Outside.V_meta_124005__k12.gather p m) (T := PEqualNP.Outside.V_meta_124005__k12.gather p T))
  | @un k a U hnew h0 hnm _ ih =>
    have ha := hb a (Finset.mem_insert_self ..)
    have hi : (a ^^^ m) &&& m = a ^^^ m := by rw [and_neg (Nat.and_self m),ha]
    have recur := ih (by rintro x hx;rcases Finset.mem_insert.mp hx with rfl | h;exact hi;exact hb _ (Finset.mem_insert_of_mem h))
    have hnew' := noimg _ _ hi hb hnew
    simp only [Finset.image_insert,gather_xor] at recur hnew' ⊢
    apply Regular.un hnew' _ _ recur
    · rw [← gather_xor]; exact hz _ hi h0
    · rw [← gather_xor]; exact hm _ hi hnm
  | @bi k a b d U hdiff hnew h0 hnm _ ih =>
    have ha := hb a (Finset.mem_insert_self ..)
    have hb' := hb b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have hi : op d a b &&& m = op d a b := by rw [op_mask,ha,hb']
    have recur := ih (by rintro x hx;rcases Finset.mem_insert.mp hx with rfl | h;exact hi;exact hb _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
    have hnew' := noimg _ _ hi hb hnew
    simp only [Finset.image_insert,gather_op] at recur hnew' ⊢
    apply Regular.bi (fun eq => hdiff (gather_inj hc ha hb' eq)) hnew' _ _ recur
    · rw [← gather_op]; exact hz _ hi h0
    · rw [← gather_op]; exact hm _ hi hnm

theorem root_used {q : ℕ} (s : Sol mask target q initial) :
    ∃ k ≤ q, ∃ L : Finset ℕ, L ⊆ rawP.toFinset ∧ Regular mask target k L := by
  have fixed : ∀ x ∈ rawP, x &&& mask = x := by decide +kernel
  obtain ⟨k,hk,L,ha,hr⟩ := s.usedCone (Or.inl rfl) (Or.inr (Or.inl rfl)) (by
    rintro x (rfl | rfl | h)
    · exact Nat.zero_and _
    · exact Nat.and_self _
    · exact fixed x h) (by decide) (by decide)
  refine ⟨k,hk,L,?_,hr⟩
  intro x hx
  obtain ⟨hx',h0,hm⟩ := ha x hx
  exact List.mem_toFinset.mpr ((hx'.resolve_left h0).resolve_left hm)

theorem project_used {r k : ℕ} {L : Finset ℕ} (h : Regular mask target k L)
    (hr : r &&& mask = r) (ht : ¬ constant r target) (p : List ℕ) :
    ∃ q, q + mass r L ≤ k ∧
      Sol (gather p r) (gather p (target &&& r)) q (gather p '' ambient r L) := by
  obtain ⟨q,hq,s⟩ := h.cone.restrict hr ht
  exact ⟨q,hq,s.gather p⟩

def rootWire (i : Fin 10) : ℕ := rawP.getD i 0
def deletionMask (i : Fin 10) : ℕ := rootWire i ^^^ mask
def retainedBits (r : ℕ) : List ℕ := (List.range 25).filter (fun b => r.testBit b)
def packedWires (r : ℕ) (p : List ℕ) : Set ℕ :=
  insert 0 (insert (gather p r) {x | x ∈ rawP.map (fun w => gather p (w &&& r))})

theorem project_root {r k : ℕ} {L : Finset ℕ} (hl : L ⊆ rawP.toFinset)
    (h : Regular mask target k L) (hr : r &&& mask = r) (ht : ¬ constant r target) (p : List ℕ) :
    ∃ q, q + mass r L ≤ k ∧ Sol (gather p r) (gather p (target &&& r)) q (packedWires r p) := by
  obtain ⟨q,hq,s⟩ := project_used h hr ht p
  refine ⟨q,hq,s.mono le_rfl ?_⟩
  rintro _ ⟨y, (rfl | rfl | ⟨a,ha,rfl⟩), rfl⟩
  · exact Or.inl (gather_zero p)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (List.mem_map.mpr ⟨_,List.mem_toFinset.mp (hl ha),rfl⟩))

theorem deletion_saves {k : ℕ} {L : Finset ℕ} (hl : L ⊆ rawP.toFinset)
    (h : Regular mask target k L) (i : Fin 10) (hi : rootWire i ∈ L) :
    let r := deletionMask i
    let p := retainedBits r
    ∃ q, q + 1 ≤ k ∧ Sol (gather p r) (gather p (target &&& r)) q (packedWires r p) := by
  have facts : ∀ i : Fin 10, deletionMask i &&& mask = deletionMask i ∧
      ¬ constant (deletionMask i) target ∧ constant (deletionMask i) (rootWire i) := by decide +kernel
  obtain ⟨ok, nonconst, dead⟩ := facts i
  obtain ⟨q,hq,sol⟩ := project_root hl h ok nonconst (retainedBits (deletionMask i))
  have pos : 0 < mass (deletionMask i) L := Finset.card_pos.mpr
    ⟨_, Finset.mem_filter.mpr ⟨hi,dead⟩⟩
  exact ⟨q,by omega,sol⟩

end PEqualNP.Outside.V_meta_124005__k12

namespace PEqualNP.Outside.V_meta_124005__k12
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def twinFull : List ℕ := [31,992,31744,1015808,33825,67650,135300,270600,541200]
def twinOmitted : List ℕ := [31,31744,1015808,33825,67650,135300,270600,541200]
def twinStock (ws : List ℕ) : Set ℕ := insert 0 (insert 1048575 {x | x ∈ ws})

theorem twin_used {k : ℕ} {L : Finset ℕ} (hl : L ⊆ rawP.toFinset)
    (h : Regular mask target k L) (i : Fin 10) (hi : rootWire i ∈ L) (ht : i = 1 ∨ i = 2) :
    ∃ q, q+1 ≤ k ∧ Sol 1048575 743023 q (twinStock twinFull) := by
  obtain ⟨q,hq,s⟩ := deletion_saves hl h i hi
  let r := deletionMask i
  let p := retainedBits r
  have hm : gather p r = 1048575 := by rcases ht with rfl|rfl <;> decide +kernel
  have hg : gather p (target &&& r) = 743023 := by rcases ht with rfl|rfl <;> decide +kernel
  have hb : ∀ w ∈ rawP, gather p (w &&& r) = 0 ∨ gather p (w &&& r) ∈ twinFull := by
    rcases ht with rfl | rfl <;> decide +kernel
  change Sol (gather p r) (gather p (target &&& r)) q (packedWires r p) at s
  rw [hm,hg] at s
  refine ⟨q,hq,s.mono le_rfl ?_⟩
  rintro x (rfl | rfl | hx)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hm)
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    rcases hb w hw with hz | hmem
    · exact Or.inl hz
    · exact Or.inr (Or.inr hmem)

theorem twin_unused {k : ℕ} {L : Finset ℕ} (hl : L ⊆ rawP.toFinset)
    (h : Regular mask target k L) (h1 : rootWire 1 ∉ L) (h2 : rootWire 2 ∉ L) :
    Sol 1048575 743023 k (twinStock twinOmitted) := by
  let p := retainedBits (deletionMask 2)
  have hm : gather p mask = 1048575 := by decide +kernel
  have hg : gather p target = 743023 := by decide +kernel
  have hb : ∀ w ∈ rawP, w ≠ rootWire 1 → w ≠ rootWire 2 → gather p w ∈ twinOmitted := by decide +kernel
  have s := h.cone.sol.gather p
  rw [hm,hg] at s
  apply s.mono le_rfl
  rintro x ⟨w,hw,rfl⟩
  exact Or.inr (Or.inr (hb w (List.mem_toFinset.mp (hl hw)) (fun e => h1 (e ▸ hw)) (fun e => h2 (e ▸ hw))))

theorem twin_lower
    (full : ¬ Sol 1048575 743023 10 (twinStock twinFull))
    (omitted : ¬ Sol 1048575 743023 11 (twinStock twinOmitted))
    (D : Circuit) (hD : FanInTwo D) (hf : PEqualNP.Represents.Represents twoGoal D) :
    12 ≤ D.size := by
  by_contra! lt
  obtain ⟨k,hk,L,hl,h⟩ := root_used (bridge D hD hf)
  have used (i : Fin 10) (hi : rootWire i ∈ L) (ht : i = 1 ∨ i = 2) : False := by
    obtain ⟨q,hq,s⟩ := twin_used hl h i hi ht
    exact full (s.mono (by omega) subset_rfl)
  by_cases h1 : rootWire 1 ∈ L
  · exact used 1 h1 (Or.inl rfl)
  by_cases h2 : rootWire 2 ∈ L
  · exact used 2 h2 (Or.inr rfl)
  exact omitted ((twin_unused hl h h1 h2).mono (by omega) subset_rfl)

end PEqualNP.Outside.V_meta_124005__k12

namespace PEqualNP.Outside.V_meta_124005__k12
open PEqualNP.Outside.V_meta_124005__k12.Grid

private lemma avail_larger {M x : ℕ} {A B : Finset ℕ} (h : A ⊆ B) (hx : inAvailM M A x) :
    inAvailM M B x := by
  rcases hx with h0 | hM | ha
  · exact Or.inl h0
  · exact Or.inr (Or.inl hM)
  · exact Or.inr (Or.inr (h ha))

private lemma build_clamped {M T k : ℕ} {S : Set ℕ} (h : Sol M T k S)
    (ht0 : T &&& M ≠ 0) (ht1 : T &&& M ≠ M) :
    ∀ A : Finset ℕ, (∀ a ∈ S, inAvailM M A (a &&& M)) →
      build (bopM M) (uopM M) (T &&& M) k A := by
  induction h with
  | @done q S hT =>
    intro A ha
    have ht := ha _ hT
    exact build_mono (k := 0) (show T &&& M ∈ A from (ht.resolve_left ht0).resolve_left ht1) (Nat.zero_le q)
  | @un q S a ha _ ih =>
    intro A hA
    let z := a ^^^ M
    have cont (B : Finset ℕ) (inc : A ⊆ B) (hz : inAvailM M B (z &&& M)) :
        build (bopM M) (uopM M) (T &&& M) q B := by
      apply ih B
      rintro x (rfl | hx)
      · exact hz
      · exact avail_larger inc (hA _ hx)
    by_cases h0 : z = 0
    · exact Or.inl (cont A (by rfl) (Or.inl (by simp [h0])))
    by_cases hM : z = M
    · exact Or.inl (cont A (by rfl) (Or.inr (Or.inl (by simp [hM]))))
    have hmem : z ∈ uopM M a := Finset.mem_filter.mpr ⟨by simp [z,Nat.xor_comm], h0,hM⟩
    rcases restrict_step_uop (show M &&& M = M by simp) A (hA _ ha) hmem with ready | ⟨x,hx,hz⟩
    · exact Or.inl (cont A (by rfl) ready)
    · exact Or.inr (Or.inr ⟨x,hx,_,hz,cont _ (Finset.subset_insert _ _) (Or.inr (Or.inr (Finset.mem_insert_self _ _)))⟩)
  | @bi q S b a c ha hc _ ih =>
    intro A hA
    let z := op b a c
    have cont (B : Finset ℕ) (inc : A ⊆ B) (hz : inAvailM M B (z &&& M)) :
        build (bopM M) (uopM M) (T &&& M) q B := by
      apply ih B
      rintro x (rfl | hx)
      · exact hz
      · exact avail_larger inc (hA _ hx)
    by_cases h0 : z = 0
    · exact Or.inl (cont A (by rfl) (Or.inl (by simp [h0])))
    by_cases hM : z = M
    · exact Or.inl (cont A (by rfl) (Or.inr (Or.inl (by simp [hM]))))
    have hmem : z ∈ bopM M a c := Finset.mem_filter.mpr ⟨by cases b <;> simp [z,op], h0,hM⟩
    rcases restrict_step_bop A (hA _ ha) (hA _ hc) hmem with ready | ⟨x,hx,y,hy,hxy,hz⟩
    · exact Or.inl (cont A (by rfl) ready)
    · exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,_,hz,cont _ (Finset.subset_insert _ _) (Or.inr (Or.inr (Finset.mem_insert_self _ _)))⟩)

private def spread : List ℕ := [0,1,2,3,4,20,20,20,20,20,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem from_upstream {k : ℕ} {bank pins : List ℕ}
    (hq : Restricted.SubRefute bank 0x1fffc1f k)
    (hp : ∀ a ∈ pins, gather spread a &&& 0x1fffc1f ∈ Restricted.avM bank 0x1fffc1f) :
    ¬ Sol 1048575 743023 k (twinStock pins) := by
  intro h
  have hs := h.gather spread
  have hM : gather spread 1048575 = 0x1fffc1f := by decide +kernel
  have hT : gather spread 743023 = TARGET_FULL &&& 0x1fffc1f := by decide +kernel
  rw [hM,hT] at hs
  have hb := build_clamped hs (by decide +kernel) (by decide +kernel) (Restricted.avM bank 0x1fffc1f)
  apply hq
  rw [Nat.and_assoc, Nat.and_self] at hb
  apply hb
  rintro a ⟨x,hx,rfl⟩
  rcases hx with rfl | rfl | hx
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (Or.inl (by decide +kernel))
  · exact Or.inr (Or.inr (hp _ hx))

theorem minor_full (hq : Restricted.SubRefute stock1023 0x1fffc1f 10) :
    ¬ Sol 1048575 743023 10 (twinStock twinFull) :=
  from_upstream hq (by decide +kernel)

theorem minor_omitted (hq : Restricted.SubRefute stock1017 0x1fffc1f 11) :
    ¬ Sol 1048575 743023 11 (twinStock twinOmitted) :=
  from_upstream hq (by decide +kernel)
theorem full_lower : ¬ Sol 1048575 743023 10 (twinStock twinFull) := minor_full z968

end PEqualNP.Outside.V_meta_124005__k12

namespace PEqualNP.Outside.V_meta_124005__k12.Witness

def wit_circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 19]⟩,
    ⟨.not, [20]⟩], 21⟩

theorem wit_gates : PEqualNP.MetaComplexity.FanInTwo wit_circuit := by
  intro g hg
  simp only [wit_circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem wit_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit_circuit := by
  decide +kernel

theorem wit_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776879 (5 * i.val + j.val)) wit_circuit := by
  decide +kernel

theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 12 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776879 (5 * i.val + j.val)) C := ⟨wit_circuit, wit_gates, wit_reads, by decide, wit_rep⟩

end PEqualNP.Outside.V_meta_124005__k12.Witness

namespace PEqualNP.Outside.V_meta_124005__k12.Fixed0cut
open PEqualNP.Outside.V_meta_124005__k12.Grid

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rebase {b old : List Nat} {M k k' : Nat} (h : Restricted.SubRefute old M k')
   (sub : Restricted.avM b M ⊆ Restricted.avM old M) (le : k ≤ k') : Restricted.SubRefute b M k :=
  fun built => h (build_mono (build_subset built sub) le)
def bank0 : List Nat := [31, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]
private theorem n3 : Restricted.SubRefute bank0 0x39c00 4 := rebase z226 (by decide +kernel) (by decide)
private theorem n4 : Restricted.SubRefute bank0 0x318c00 4 := rebase z395 (by decide +kernel) (by decide)
private theorem n5 : Restricted.SubRefute bank0 0x529400 4 := rebase z230 (by decide +kernel) (by decide)
private theorem n6 : Restricted.SubRefute bank0 0x631800 4 := rebase z231 (by decide +kernel) (by decide)
private theorem n7 : Restricted.SubRefute bank0 0x701c00 4 := rebase z232 (by decide +kernel) (by decide)
private theorem n8 : Restricted.SubRefute bank0 0x738000 4 := rebase z399 (by decide +kernel) (by decide)
def jn2 : Job := ⟨0x739c00, 0x628c00, 0x3ffff, 0x820820820, 0x8a28a28a2, 7, [(0x39c00,5), (0x318c00,5), (0x529400,5), (0x631800,5), (0x701c00,5), (0x738000,5)], [inputWord 0x38000 0xfc0 0x12492 0x1000000 0x0, inputWord 0x210800 0x7038 0x12492 0x1000 0x0, inputWord 0x421000 0x38e00 0x9249 0x40 0x0, inputWord 0x700000 0x3f000 0x24924 0x1 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n2 : Restricted.SubRefute bank0 0x739c00 7 := Restricted.jobWith bank0 jn2 [] (by decide +kernel) (ball_cons n3 (ball_cons n4 (ball_cons n5 (ball_cons n6 (ball_cons n7 (ball_cons n8 ball_nil)))))) ball_nil (by decide +kernel)
private theorem n9 : Restricted.SubRefute bank0 0x39c07 5 := rebase z201 (by decide +kernel) (by decide)
private theorem n10 : Restricted.SubRefute bank0 0x701c07 5 := rebase z206 (by decide +kernel) (by decide)
private theorem n11 : Restricted.SubRefute bank0 0x738007 5 := rebase z376 (by decide +kernel) (by decide)
private theorem n12 : Restricted.SubRefute bank0 0x529405 5 := rebase z198 (by decide +kernel) (by decide)
private theorem n13 : Restricted.SubRefute bank0 0x631806 5 := rebase z199 (by decide +kernel) (by decide)
private theorem n15 : Restricted.SubRefute bank0 0x318003 4 := rebase z394 (by decide +kernel) (by decide)
def jn14 : Job := ⟨0x318c03, 0x208c03, 0xfff, 0x820, 0x7df, 4, [(0x318003,5), (0x318c00,5)], [inputWord 0x3 0xf 0x0 0x40 0x0, inputWord 0x18000 0x300 0x555 0x0 0x0, inputWord 0x210802 0xccc 0x555 0x0 0x0, inputWord 0x300000 0xc00 0xaaa 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n14 : Restricted.SubRefute bank0 0x318c03 4 := Restricted.jobWith bank0 jn14 [] (by decide +kernel) (ball_cons n15 (ball_cons n4 ball_nil)) ball_nil (by decide +kernel)
private theorem n16 : Restricted.SubRefute bank0 0x31806 4 := rebase z225 (by decide +kernel) (by decide)
private theorem n17 : Restricted.SubRefute bank0 0x501405 4 := rebase z229 (by decide +kernel) (by decide)
def jn1 : Job := ⟨0x739c07, 0x628c07, 0x7ffffff, 0x820820820820820820820820, 0x8e38e38e38e38e38a28a28a0, 8, [(0x739c00,8), (0x39c07,6), (0x701c07,6), (0x738007,6), (0x529405,6), (0x631806,6), (0x318c03,5), (0x31806,5), (0x39c00,5), (0x318003,5), (0x318c00,5), (0x501405,5), (0x529400,5), (0x631800,5), (0x701c00,5), (0x738000,5)], [inputWord 0x7 0x1ff 0x0 0x41041001001000000000001 0x0, inputWord 0x38000 0x1f8000 0x2492492 0x1000040000000000001000 0x0, inputWord 0x210802 0xe07038 0x2492492 0x1040000000001000000 0x0, inputWord 0x421004 0x71c01c0 0x1249249 0x1040001000000000 0x0, inputWord 0x700000 0x7e00000 0x4924924 0x1040000000040 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n1 : Restricted.SubRefute bank0 0x739c07 8 := Restricted.jobWith bank0 jn1 [] (by decide +kernel) (ball_cons n2 (ball_cons n9 (ball_cons n10 (ball_cons n11 (ball_cons n12 (ball_cons n13 (ball_cons n14 (ball_cons n16 (ball_cons n3 (ball_cons n15 (ball_cons n4 (ball_cons n17 (ball_cons n5 (ball_cons n6 (ball_cons n7 (ball_cons n8 ball_nil)))))))))))))))) ball_nil (by decide +kernel)
private theorem n20 : Restricted.SubRefute bank0 0x5415 4 := rebase z221 (by decide +kernel) (by decide)
private theorem n21 : Restricted.SubRefute bank0 0x1104411 4 := rebase z402 (by decide +kernel) (by decide)
private theorem n22 : Restricted.SubRefute bank0 0x1405014 4 := rebase z233 (by decide +kernel) (by decide)
private theorem n23 : Restricted.SubRefute bank0 0x1500015 4 := rebase z406 (by decide +kernel) (by decide)
private theorem n24 : Restricted.SubRefute bank0 0x1505400 4 := rebase z234 (by decide +kernel) (by decide)
def jn19 : Job := ⟨0x1505415, 0x1404405, 0x3ffff, 0x820820820, 0x8a28a28a2, 7, [(0x5415,5), (0x501405,5), (0x1104411,5), (0x1405014,5), (0x1500015,5), (0x1505400,5)], [inputWord 0x15 0x3f 0x9249 0x40000000 0x0, inputWord 0x401004 0x7038 0x12492 0x1000 0x0, inputWord 0x1004010 0x38e00 0x9249 0x40 0x0, inputWord 0x1500000 0x3f000 0x24924 0x1 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n19 : Restricted.SubRefute bank0 0x1505415 7 := Restricted.jobWith bank0 jn19 [] (by decide +kernel) (ball_cons n20 (ball_cons n17 (ball_cons n21 (ball_cons n22 (ball_cons n23 (ball_cons n24 ball_nil)))))) ball_nil (by decide +kernel)
private theorem n25 : Restricted.SubRefute bank0 0xad415 5 := rebase z202 (by decide +kernel) (by decide)
private theorem n26 : Restricted.SubRefute bank0 0x15a8015 5 := rebase z386 (by decide +kernel) (by decide)
private theorem n27 : Restricted.SubRefute bank0 0x15ad400 5 := rebase z210 (by decide +kernel) (by decide)
private theorem n28 : Restricted.SubRefute bank0 0x14a5014 5 := rebase z200 (by decide +kernel) (by decide)
private theorem n30 : Restricted.SubRefute bank0 0x1188011 4 := rebase z403 (by decide +kernel) (by decide)
def jn29 : Job := ⟨0x118c411, 0x108c401, 0xfff, 0x820, 0x7df, 4, [(0x1104411,5), (0x1188011,5)], [inputWord 0x11 0x3 0x555 0x0 0x0, inputWord 0x88000 0x3c0 0x0 0x1 0x0, inputWord 0x1084010 0xf30 0x555 0x0 0x0, inputWord 0x1100000 0xc00 0xaaa 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n29 : Restricted.SubRefute bank0 0x118c411 4 := Restricted.jobWith bank0 jn29 [] (by decide +kernel) (ball_cons n21 (ball_cons n30 ball_nil)) ball_nil (by decide +kernel)
private theorem n31 : Restricted.SubRefute bank0 0xa5014 4 := rebase z227 (by decide +kernel) (by decide)
def jn18 : Job := ⟨0x15ad415, 0x14ac405, 0x7ffffff, 0x820820820820820820820820, 0x8e38e38e38e38e38a28a28a0, 8, [(0x1505415,8), (0xad415,6), (0x15a8015,6), (0x15ad400,6), (0x529405,6), (0x14a5014,6), (0x118c411,5), (0x5415,5), (0xa5014,5), (0x501405,5), (0x529400,5), (0x1104411,5), (0x1188011,5), (0x1405014,5), (0x1500015,5), (0x1505400,5)], [inputWord 0x15 0x3f 0x1249249 0x40000001000000000040000 0x0, inputWord 0xa8000 0x1ff000 0x0 0x41040040040040000000001 0x0, inputWord 0x421004 0xe38038 0x2492492 0x1040000001000000000 0x0, inputWord 0x1084010 0x71c0e00 0x1249249 0x1040000001000000 0x0, inputWord 0x1500000 0x7e00000 0x4924924 0x1040000000040 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n18 : Restricted.SubRefute bank0 0x15ad415 8 := Restricted.jobWith bank0 jn18 [] (by decide +kernel) (ball_cons n19 (ball_cons n25 (ball_cons n26 (ball_cons n27 (ball_cons n12 (ball_cons n28 (ball_cons n29 (ball_cons n20 (ball_cons n31 (ball_cons n17 (ball_cons n5 (ball_cons n21 (ball_cons n30 (ball_cons n22 (ball_cons n23 (ball_cons n24 ball_nil)))))))))))))))) ball_nil (by decide +kernel)
private theorem n33 : Restricted.SubRefute bank0 0x1304c13 5 := rebase z382 (by decide +kernel) (by decide)
private theorem n34 : Restricted.SubRefute bank0 0x1605816 5 := rebase z211 (by decide +kernel) (by decide)
private theorem n35 : Restricted.SubRefute bank0 0x1700017 5 := rebase z367 (by decide +kernel) (by decide)
private theorem n36 : Restricted.SubRefute bank0 0x1705c00 5 := rebase z368 (by decide +kernel) (by decide)
private theorem n38 : Restricted.SubRefute bank0 0x5816 4 := rebase z222 (by decide +kernel) (by decide)
def jn37 : Job := ⟨0x5c17, 0x4c07, 0xfff, 0x820, 0x7df, 4, [(0x5415,5), (0x5816,5)], [inputWord 0x17 0x3f 0x555 0x0 0x0, inputWord 0x802 0x30c 0x0 0x1 0x0, inputWord 0x1004 0x30 0xaaa 0x0 0x0, inputWord 0x4010 0xc00 0x555 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n37 : Restricted.SubRefute bank0 0x5c17 4 := Restricted.jobWith bank0 jn37 [] (by decide +kernel) (ball_cons n20 (ball_cons n38 ball_nil)) ball_nil (by decide +kernel)
private theorem n39 : Restricted.SubRefute bank0 0x1300013 4 := rebase z404 (by decide +kernel) (by decide)
def jn32 : Job := ⟨0x1705c17, 0x1604c07, 0x7ffffff, 0x820820820820820820820820, 0x8e38e38e38e38e38a28a28a0, 8, [(0x1505415,8), (0x701c07,6), (0x1304c13,6), (0x1605816,6), (0x1700017,6), (0x1705c00,6), (0x5c17,5), (0x5415,5), (0x5816,5), (0x501405,5), (0x701c00,5), (0x1104411,5), (0x1300013,5), (0x1405014,5), (0x1500015,5), (0x1505400,5)], [inputWord 0x17 0x1ff 0x1249249 0x40000001000000040000000 0x0, inputWord 0x200802 0x1c7038 0x0 0x41040040040040000000001 0x0, inputWord 0x401004 0xe001c0 0x2492492 0x1040000000000001000 0x0, inputWord 0x1004010 0x7038000 0x1249249 0x1040000000000040 0x0, inputWord 0x1700000 0x7fc0000 0x4924924 0x1041000000000 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n32 : Restricted.SubRefute bank0 0x1705c17 8 := Restricted.jobWith bank0 jn32 [] (by decide +kernel) (ball_cons n19 (ball_cons n10 (ball_cons n33 (ball_cons n34 (ball_cons n35 (ball_cons n36 (ball_cons n37 (ball_cons n20 (ball_cons n38 (ball_cons n17 (ball_cons n7 (ball_cons n21 (ball_cons n39 (ball_cons n22 (ball_cons n23 (ball_cons n24 ball_nil)))))))))))))))) ball_nil (by decide +kernel)
private theorem n41 : Restricted.SubRefute bank0 0x139cc00 5 := rebase z384 (by decide +kernel) (by decide)
private theorem n42 : Restricted.SubRefute bank0 0x16b5800 5 := rebase z212 (by decide +kernel) (by decide)
private theorem n43 : Restricted.SubRefute bank0 0x17b8000 5 := rebase z369 (by decide +kernel) (by decide)
private theorem n45 : Restricted.SubRefute bank0 0xb5800 4 := rebase z228 (by decide +kernel) (by decide)
def jn44 : Job := ⟨0xbdc00, 0xacc00, 0xfff, 0x820, 0x7df, 4, [(0x39c00,5), (0xb5800,5)], [inputWord 0x10800 0xc 0xaaa 0x0 0x0, inputWord 0x21000 0x300 0x555 0x0 0x0, inputWord 0x84000 0xc30 0x0 0x1 0x0, inputWord 0xb8000 0xfc0 0xaaa 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n44 : Restricted.SubRefute bank0 0xbdc00 4 := Restricted.jobWith bank0 jn44 [] (by decide +kernel) (ball_cons n3 (ball_cons n45 ball_nil)) ball_nil (by decide +kernel)
private theorem n46 : Restricted.SubRefute bank0 0x1398000 4 := rebase z405 (by decide +kernel) (by decide)
def jn40 : Job := ⟨0x17bdc00, 0x16acc00, 0x7ffffff, 0x820820820820820820820820, 0x8e38e38e38e38e38a28a28a0, 8, [(0x739c00,8), (0x139cc00,6), (0x15ad400,6), (0x16b5800,6), (0x1705c00,6), (0x17b8000,6), (0xbdc00,5), (0x39c00,5), (0xb5800,5), (0x318c00,5), (0x529400,5), (0x631800,5), (0x701c00,5), (0x738000,5), (0x1398000,5), (0x1505400,5)], [inputWord 0xb8000 0x3fe00 0x2492492 0x40001000000000001000000 0x0, inputWord 0x210800 0x1c0038 0x2492492 0x40000001000000000001000 0x0, inputWord 0x421000 0xe07000 0x1249249 0x1000000040000000000040 0x0, inputWord 0x1084000 0x70381c0 0x0 0x41041040040000000001 0x0, inputWord 0x1700000 0x7fc0000 0x4924924 0x1041000000000 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n40 : Restricted.SubRefute bank0 0x17bdc00 8 := Restricted.jobWith bank0 jn40 [] (by decide +kernel) (ball_cons n2 (ball_cons n41 (ball_cons n27 (ball_cons n42 (ball_cons n36 (ball_cons n43 (ball_cons n44 (ball_cons n3 (ball_cons n45 (ball_cons n4 (ball_cons n5 (ball_cons n6 (ball_cons n7 (ball_cons n8 (ball_cons n46 (ball_cons n24 ball_nil)))))))))))))))) ball_nil (by decide +kernel)
private theorem n48 : Restricted.SubRefute bank0 0xb5816 5 := rebase z203 (by decide +kernel) (by decide)
private theorem n50 : Restricted.SubRefute bank0 0x94812 3 := rebase z247 (by decide +kernel) (by decide)
private theorem n51 : Restricted.SubRefute bank0 0x98013 3 := rebase z248 (by decide +kernel) (by decide)
def jn49 : Job := ⟨0x9cc13, 0x8cc03, 0x3fff, 0x820, 0x7df, 3, [(0x94812,4), (0x98013,4)], [inputWord 0x13 0xf 0x1555 0x0 0x0, inputWord 0x10802 0xcc 0x2aaa 0x0 0x0, inputWord 0x84010 0x3300 0x1555 0x0 0x0, inputWord 0x98000 0x3c00 0x2aaa 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n49 : Restricted.SubRefute bank0 0x9cc13 3 := Restricted.jobWith bank0 jn49 [] (by decide +kernel) (ball_cons n50 (ball_cons n51 ball_nil)) ball_nil (by decide +kernel)
private theorem n53 : Restricted.SubRefute bank0 0xb0016 3 := rebase z249 (by decide +kernel) (by decide)
def jn52 : Job := ⟨0xb8017, 0xa8007, 0xfff, 0x820, 0x7df, 3, [(0x98013,4), (0xb0016,4)], [inputWord 0x17 0x3f 0x555 0x0 0x0, inputWord 0x10002 0xc 0xaaa 0x0 0x0, inputWord 0x20004 0x330 0x0 0x1 0x0, inputWord 0x80010 0xc00 0x555 0x0 0x0, inputWord 0xb8000 0xfc0 0xaaa 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n52 : Restricted.SubRefute bank0 0xb8017 3 := Restricted.jobWith bank0 jn52 [] (by decide +kernel) (ball_cons n51 (ball_cons n53 ball_nil)) ball_nil (by decide +kernel)
def jn47 : Job := ⟨0xbdc17, 0xacc07, 0x7ffffff, 0x820820820820820820820820, 0x8e38e38e28a28a28a28a1861, 7, [(0x39c07,6), (0xad415,6), (0xb5816,6), (0x5c17,5), (0xbdc00,5), (0x5415,5), (0x5816,5), (0x31806,5), (0x39c00,5), (0xa5014,5), (0xb5800,5), (0x9cc13,4), (0xb8017,4), (0x94812,4), (0x98013,4), (0xb0016,4)], [inputWord 0x17 0x1ff 0x1249249 0x1001000001000000 0x0, inputWord 0x10802 0x7038 0x4924924 0x40000040000040 0x0, inputWord 0x21004 0xe001c0 0x2492492 0x1040040000000000000000 0x0, inputWord 0x84010 0x7038000 0x1249249 0x1040000000001 0x0, inputWord 0xb8000 0x7fc0000 0x4924924 0x1040040000 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n47 : Restricted.SubRefute bank0 0xbdc17 7 := Restricted.jobWith bank0 jn47 [] (by decide +kernel) (ball_cons n9 (ball_cons n25 (ball_cons n48 (ball_cons n37 (ball_cons n44 (ball_cons n20 (ball_cons n38 (ball_cons n16 (ball_cons n3 (ball_cons n31 (ball_cons n45 (ball_cons n49 (ball_cons n52 (ball_cons n50 (ball_cons n51 (ball_cons n53 ball_nil)))))))))))))))) ball_nil (by decide +kernel)
private theorem n55 : Restricted.SubRefute bank0 0x1398013 5 := rebase z208 (by decide +kernel) (by decide)
private theorem n57 : Restricted.SubRefute bank0 0x1290012 3 := rebase z258 (by decide +kernel) (by decide)
def jn56 : Job := ⟨0x1294812, 0x1284802, 0xfff, 0x820, 0x7df, 3, [(0x94812,4), (0x1290012,4)], [inputWord 0x12 0x3 0x555 0x0 0x0, inputWord 0x90000 0xc0 0xaaa 0x0 0x0, inputWord 0x210802 0x30f 0xaaa 0x0 0x0, inputWord 0x1084010 0xcf0 0x555 0x0 0x0, inputWord 0x1200000 0xf00 0x0 0x1 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n56 : Restricted.SubRefute bank0 0x1294812 3 := Restricted.jobWith bank0 jn56 [] (by decide +kernel) (ball_cons n50 (ball_cons n57 ball_nil)) ball_nil (by decide +kernel)
def jn54 : Job := ⟨0x139cc13, 0x128cc03, 0x7ffffff, 0x820820820820820820820820, 0x8e38e38e28a28a28a28a1861, 7, [(0x1304c13,6), (0x1398013,6), (0x139cc00,6), (0x318c03,5), (0x118c411,5), (0x318003,5), (0x318c00,5), (0x1104411,5), (0x1188011,5), (0x1300013,5), (0x1398000,5), (0x9cc13,4), (0x1294812,4), (0x94812,4), (0x98013,4), (0x1290012,4)], [inputWord 0x13 0x3f 0x1249249 0x1000001000001000 0x0, inputWord 0x98000 0x1f8000 0x2492492 0x40040000000001 0x0, inputWord 0x210802 0xe00e38 0x2492492 0x1040001000000 0x0, inputWord 0x1084010 0x71c7000 0x1249249 0x1040040000 0x0, inputWord 0x1300000 0x7e00000 0x4924924 0x1040040000000000000000 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n54 : Restricted.SubRefute bank0 0x139cc13 7 := Restricted.jobWith bank0 jn54 [] (by decide +kernel) (ball_cons n33 (ball_cons n55 (ball_cons n41 (ball_cons n14 (ball_cons n29 (ball_cons n15 (ball_cons n4 (ball_cons n21 (ball_cons n30 (ball_cons n39 (ball_cons n46 (ball_cons n49 (ball_cons n56 (ball_cons n50 (ball_cons n51 (ball_cons n57 ball_nil)))))))))))))))) ball_nil (by decide +kernel)
private theorem n58 : Restricted.SubRefute bank0 0x16b5816 6 := rebase z188 (by decide +kernel) (by decide)
private theorem n59 : Restricted.SubRefute bank0 0x17b8017 6 := rebase z354 (by decide +kernel) (by decide)
def jn0 : Job := ⟨0x17bdc17, 0x16acc07, 0xffffffffffff, 0x820820820820820, 0x8e38a28a2861861, 10, [(0x739c07,9), (0x15ad415,9), (0x1705c17,9), (0x17bdc00,9), (0xbdc17,8), (0x139cc13,8), (0x739c00,8), (0x1505415,8), (0x16b5816,7), (0x17b8017,7)], [inputWord 0x17 0xfff 0x111111111111 0x1000040000 0x0, inputWord 0xb8000 0xfff000000 0x444444444444 0x40000001000 0x0, inputWord 0x210802 0xf0000f00f0 0x444444444444 0x40000000040 0x0, inputWord 0x421004 0xf00f0000f00 0x222222222222 0x40000000 0x0, inputWord 0x1084010 0xf00f00f00000 0x111111111111 0x1000000001 0x0, inputWord 0x1700000 0xfff000000000 0x888888888888 0x1000000 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n0 : Restricted.SubRefute bank0 0x17bdc17 10 := Restricted.jobWith bank0 jn0 [] (by decide +kernel) (ball_cons n1 (ball_cons n18 (ball_cons n32 (ball_cons n40 (ball_cons n47 (ball_cons n54 (ball_cons n2 (ball_cons n19 (ball_cons n58 (ball_cons n59 ball_nil)))))))))) ball_nil (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem result0cut : Restricted.SubRefute bank0 0x17bdc17 10 := n0
end PEqualNP.Outside.V_meta_124005__k12.Fixed0cut

namespace PEqualNP.Outside.V_meta_124005__k12.Fixed4cut
open PEqualNP.Outside.V_meta_124005__k12.Grid

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rebase {b old : List Nat} {M k k' : Nat} (h : Restricted.SubRefute old M k')
   (sub : Restricted.avM b M ⊆ Restricted.avM old M) (le : k ≤ k') : Restricted.SubRefute b M k :=
  fun built => h (build_mono (build_subset built sub) le)
def bank4 : List Nat := [31, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]
private theorem n3 : Restricted.SubRefute bank4 0x5816 4 := rebase z222 (by decide +kernel) (by decide)
private theorem n4 : Restricted.SubRefute bank4 0x31806 4 := rebase z225 (by decide +kernel) (by decide)
private theorem n5 : Restricted.SubRefute bank4 0x94812 4 := rebase z710 (by decide +kernel) (by decide)
private theorem n6 : Restricted.SubRefute bank4 0xa5014 4 := rebase z227 (by decide +kernel) (by decide)
private theorem n7 : Restricted.SubRefute bank4 0xb0016 4 := rebase z713 (by decide +kernel) (by decide)
private theorem n8 : Restricted.SubRefute bank4 0xb5800 4 := rebase z228 (by decide +kernel) (by decide)
def jn2 : Job := ⟨0xb5816, 0xa4806, 0x3ffff, 0x820820820, 0x8a28a28a2, 7, [(0x5816,5), (0x31806,5), (0x94812,5), (0xa5014,5), (0xb0016,5), (0xb5800,5)], [inputWord 0x16 0x3f 0x9249 0x40000000 0x0, inputWord 0x10802 0x1c7 0x24924 0x40000 0x0, inputWord 0x21004 0x7038 0x12492 0x1000 0x0, inputWord 0xb0000 0x3f000 0x24924 0x1 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n2 : Restricted.SubRefute bank4 0xb5816 7 := Restricted.jobWith bank4 jn2 [] (by decide +kernel) (ball_cons n3 (ball_cons n4 (ball_cons n5 (ball_cons n6 (ball_cons n7 (ball_cons n8 ball_nil)))))) ball_nil (by decide +kernel)
private theorem n9 : Restricted.SubRefute bank4 0x39c07 5 := rebase z201 (by decide +kernel) (by decide)
private theorem n10 : Restricted.SubRefute bank4 0x9cc13 5 := rebase z692 (by decide +kernel) (by decide)
private theorem n11 : Restricted.SubRefute bank4 0xad415 5 := rebase z202 (by decide +kernel) (by decide)
private theorem n12 : Restricted.SubRefute bank4 0x5c17 5 := rebase z680 (by decide +kernel) (by decide)
private theorem n13 : Restricted.SubRefute bank4 0xb8017 5 := rebase z684 (by decide +kernel) (by decide)
private theorem n15 : Restricted.SubRefute bank4 0x39c00 4 := rebase z226 (by decide +kernel) (by decide)
def jn14 : Job := ⟨0xbdc00, 0xacc00, 0xfff, 0x820, 0x7df, 4, [(0x39c00,5), (0xb5800,5)], [inputWord 0x8400 0xc3 0x0 0x40 0x0, inputWord 0x10800 0xc 0xaaa 0x0 0x0, inputWord 0x21000 0x300 0x555 0x0 0x0, inputWord 0xb8000 0xfc0 0xaaa 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n14 : Restricted.SubRefute bank4 0xbdc00 4 := Restricted.jobWith bank4 jn14 [] (by decide +kernel) (ball_cons n15 (ball_cons n8 ball_nil)) ball_nil (by decide +kernel)
private theorem n16 : Restricted.SubRefute bank4 0x5415 4 := rebase z221 (by decide +kernel) (by decide)
private theorem n17 : Restricted.SubRefute bank4 0x98013 4 := rebase z711 (by decide +kernel) (by decide)
def jn1 : Job := ⟨0xbdc17, 0xacc07, 0x7ffffff, 0x820820820820820820820820, 0x8e38e38e38e38e38a28a28a0, 8, [(0xb5816,8), (0x39c07,6), (0x9cc13,6), (0xad415,6), (0x5c17,6), (0xb8017,6), (0xbdc00,5), (0x5415,5), (0x5816,5), (0x31806,5), (0x39c00,5), (0x94812,5), (0x98013,5), (0xa5014,5), (0xb0016,5), (0xb5800,5)], [inputWord 0x17 0x1ff 0x1249249 0x40000001000001000000000 0x0, inputWord 0x8401 0x1c0e07 0x0 0x41040040041000000000001 0x0, inputWord 0x10802 0x7038 0x4924924 0x40000000040000040000 0x0, inputWord 0x21004 0xe001c0 0x2492492 0x1040000000000001000 0x0, inputWord 0xb8000 0x7fc0000 0x4924924 0x1040001000000 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n1 : Restricted.SubRefute bank4 0xbdc17 8 := Restricted.jobWith bank4 jn1 [] (by decide +kernel) (ball_cons n2 (ball_cons n9 (ball_cons n10 (ball_cons n11 (ball_cons n12 (ball_cons n13 (ball_cons n14 (ball_cons n16 (ball_cons n3 (ball_cons n4 (ball_cons n15 (ball_cons n5 (ball_cons n17 (ball_cons n6 (ball_cons n7 (ball_cons n8 ball_nil)))))))))))))))) ball_nil (by decide +kernel)
private theorem n20 : Restricted.SubRefute bank4 0x501405 4 := rebase z229 (by decide +kernel) (by decide)
private theorem n21 : Restricted.SubRefute bank4 0x1104411 4 := rebase z717 (by decide +kernel) (by decide)
private theorem n22 : Restricted.SubRefute bank4 0x1405014 4 := rebase z233 (by decide +kernel) (by decide)
private theorem n23 : Restricted.SubRefute bank4 0x1500015 4 := rebase z722 (by decide +kernel) (by decide)
private theorem n24 : Restricted.SubRefute bank4 0x1505400 4 := rebase z234 (by decide +kernel) (by decide)
def jn19 : Job := ⟨0x1505415, 0x1404405, 0x3ffff, 0x820820820, 0x8a28a28a2, 7, [(0x5415,5), (0x501405,5), (0x1104411,5), (0x1405014,5), (0x1500015,5), (0x1505400,5)], [inputWord 0x15 0x3f 0x9249 0x40000000 0x0, inputWord 0x100401 0x1c7 0x24924 0x40000 0x0, inputWord 0x401004 0x7038 0x12492 0x1000 0x0, inputWord 0x1500000 0x3f000 0x24924 0x1 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n19 : Restricted.SubRefute bank4 0x1505415 7 := Restricted.jobWith bank4 jn19 [] (by decide +kernel) (ball_cons n16 (ball_cons n20 (ball_cons n21 (ball_cons n22 (ball_cons n23 (ball_cons n24 ball_nil)))))) ball_nil (by decide +kernel)
private theorem n25 : Restricted.SubRefute bank4 0x15a8015 5 := rebase z699 (by decide +kernel) (by decide)
private theorem n26 : Restricted.SubRefute bank4 0x15ad400 5 := rebase z210 (by decide +kernel) (by decide)
private theorem n27 : Restricted.SubRefute bank4 0x529405 5 := rebase z198 (by decide +kernel) (by decide)
private theorem n28 : Restricted.SubRefute bank4 0x14a5014 5 := rebase z200 (by decide +kernel) (by decide)
private theorem n30 : Restricted.SubRefute bank4 0x1188011 4 := rebase z718 (by decide +kernel) (by decide)
def jn29 : Job := ⟨0x118c411, 0x108c401, 0xfff, 0x820, 0x7df, 4, [(0x1104411,5), (0x1188011,5)], [inputWord 0x11 0x3 0x555 0x0 0x0, inputWord 0x88000 0x3c0 0x0 0x1 0x0, inputWord 0x108401 0xcf 0xaaa 0x0 0x0, inputWord 0x1100000 0xc00 0xaaa 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n29 : Restricted.SubRefute bank4 0x118c411 4 := Restricted.jobWith bank4 jn29 [] (by decide +kernel) (ball_cons n21 (ball_cons n30 ball_nil)) ball_nil (by decide +kernel)
private theorem n31 : Restricted.SubRefute bank4 0x529400 4 := rebase z230 (by decide +kernel) (by decide)
def jn18 : Job := ⟨0x15ad415, 0x14ac405, 0x7ffffff, 0x820820820820820820820820, 0x8e38e38e38e38e38a28a28a0, 8, [(0x1505415,8), (0xad415,6), (0x15a8015,6), (0x15ad400,6), (0x529405,6), (0x14a5014,6), (0x118c411,5), (0x5415,5), (0xa5014,5), (0x501405,5), (0x529400,5), (0x1104411,5), (0x1188011,5), (0x1405014,5), (0x1500015,5), (0x1505400,5)], [inputWord 0x15 0x3f 0x1249249 0x40000001000000000040000 0x0, inputWord 0xa8000 0x1ff000 0x0 0x41040040040040000000001 0x0, inputWord 0x108401 0x71c7 0x4924924 0x40000001000040000000 0x0, inputWord 0x421004 0xe38038 0x2492492 0x1040000001000000000 0x0, inputWord 0x1500000 0x7e00000 0x4924924 0x1040000000040 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n18 : Restricted.SubRefute bank4 0x15ad415 8 := Restricted.jobWith bank4 jn18 [] (by decide +kernel) (ball_cons n19 (ball_cons n11 (ball_cons n25 (ball_cons n26 (ball_cons n27 (ball_cons n28 (ball_cons n29 (ball_cons n16 (ball_cons n6 (ball_cons n20 (ball_cons n31 (ball_cons n21 (ball_cons n30 (ball_cons n22 (ball_cons n23 (ball_cons n24 ball_nil)))))))))))))))) ball_nil (by decide +kernel)
private theorem n33 : Restricted.SubRefute bank4 0x1605816 5 := rebase z211 (by decide +kernel) (by decide)
private theorem n34 : Restricted.SubRefute bank4 0x16b0016 5 := rebase z701 (by decide +kernel) (by decide)
private theorem n35 : Restricted.SubRefute bank4 0x16b5800 5 := rebase z212 (by decide +kernel) (by decide)
private theorem n36 : Restricted.SubRefute bank4 0x631806 5 := rebase z199 (by decide +kernel) (by decide)
private theorem n38 : Restricted.SubRefute bank4 0x1290012 4 := rebase z719 (by decide +kernel) (by decide)
def jn37 : Job := ⟨0x1294812, 0x1284802, 0xfff, 0x820, 0x7df, 4, [(0x94812,5), (0x1290012,5)], [inputWord 0x12 0x3 0x555 0x0 0x0, inputWord 0x90000 0xc0 0xaaa 0x0 0x0, inputWord 0x210802 0x30f 0xaaa 0x0 0x0, inputWord 0x1200000 0xf00 0x0 0x1 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n37 : Restricted.SubRefute bank4 0x1294812 4 := Restricted.jobWith bank4 jn37 [] (by decide +kernel) (ball_cons n5 (ball_cons n38 ball_nil)) ball_nil (by decide +kernel)
private theorem n39 : Restricted.SubRefute bank4 0x631800 4 := rebase z231 (by decide +kernel) (by decide)
def jn32 : Job := ⟨0x16b5816, 0x16a4806, 0x7ffffff, 0x820820820820820820820820, 0x8e38e38e38e38e38a28a28a0, 8, [(0xb5816,8), (0x1605816,6), (0x16b0016,6), (0x16b5800,6), (0x631806,6), (0x14a5014,6), (0x1294812,5), (0x5816,5), (0x31806,5), (0x94812,5), (0xa5014,5), (0xb0016,5), (0xb5800,5), (0x631800,5), (0x1290012,5), (0x1405014,5)], [inputWord 0x16 0x3f 0x1249249 0x41000000000000040000 0x0, inputWord 0xb0000 0x3f000 0x4924924 0x40000000000040000000040 0x0, inputWord 0x210802 0x1c01c7 0x4924924 0x40000001000000040000000 0x0, inputWord 0x421004 0xe07038 0x2492492 0x1000000040001000000000 0x0, inputWord 0x1600000 0x7fc0000 0x0 0x1041041040000000001 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n32 : Restricted.SubRefute bank4 0x16b5816 8 := Restricted.jobWith bank4 jn32 [] (by decide +kernel) (ball_cons n2 (ball_cons n33 (ball_cons n34 (ball_cons n35 (ball_cons n36 (ball_cons n28 (ball_cons n37 (ball_cons n3 (ball_cons n4 (ball_cons n5 (ball_cons n6 (ball_cons n7 (ball_cons n8 (ball_cons n39 (ball_cons n38 (ball_cons n22 ball_nil)))))))))))))))) ball_nil (by decide +kernel)
private theorem n41 : Restricted.SubRefute bank4 0x701c07 5 := rebase z206 (by decide +kernel) (by decide)
private theorem n42 : Restricted.SubRefute bank4 0x1304c13 5 := rebase z696 (by decide +kernel) (by decide)
private theorem n43 : Restricted.SubRefute bank4 0x1700017 5 := rebase z688 (by decide +kernel) (by decide)
private theorem n45 : Restricted.SubRefute bank4 0x701c00 4 := rebase z232 (by decide +kernel) (by decide)
def jn44 : Job := ⟨0x1705c00, 0x1604c00, 0xfff, 0x820, 0x7df, 4, [(0x701c00,5), (0x1505400,5)], [inputWord 0x100400 0x3 0xaaa 0x0 0x0, inputWord 0x200800 0xcc 0x0 0x40 0x0, inputWord 0x401000 0x300 0x555 0x0 0x0, inputWord 0x1700000 0xfc0 0xaaa 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n44 : Restricted.SubRefute bank4 0x1705c00 4 := Restricted.jobWith bank4 jn44 [] (by decide +kernel) (ball_cons n45 (ball_cons n24 ball_nil)) ball_nil (by decide +kernel)
private theorem n46 : Restricted.SubRefute bank4 0x1300013 4 := rebase z720 (by decide +kernel) (by decide)
def jn40 : Job := ⟨0x1705c17, 0x1604c07, 0x7ffffff, 0x820820820820820820820820, 0x8e38e38e38e38e38a28a28a0, 8, [(0x1505415,8), (0x701c07,6), (0x1304c13,6), (0x1605816,6), (0x5c17,6), (0x1700017,6), (0x1705c00,5), (0x5415,5), (0x5816,5), (0x501405,5), (0x701c00,5), (0x1104411,5), (0x1300013,5), (0x1405014,5), (0x1500015,5), (0x1505400,5)], [inputWord 0x17 0x1ff 0x1249249 0x40000001000001000000000 0x0, inputWord 0x100401 0xe07 0x4924924 0x40000001000000040000 0x0, inputWord 0x200802 0x1c7038 0x0 0x41040040040040000000001 0x0, inputWord 0x401004 0xe001c0 0x2492492 0x1040000000000001000 0x0, inputWord 0x1700000 0x7fc0000 0x4924924 0x1040001000000 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n40 : Restricted.SubRefute bank4 0x1705c17 8 := Restricted.jobWith bank4 jn40 [] (by decide +kernel) (ball_cons n19 (ball_cons n41 (ball_cons n42 (ball_cons n33 (ball_cons n12 (ball_cons n43 (ball_cons n44 (ball_cons n16 (ball_cons n3 (ball_cons n20 (ball_cons n45 (ball_cons n21 (ball_cons n46 (ball_cons n22 (ball_cons n23 (ball_cons n24 ball_nil)))))))))))))))) ball_nil (by decide +kernel)
private theorem n48 : Restricted.SubRefute bank4 0x1398013 5 := rebase z208 (by decide +kernel) (by decide)
private theorem n50 : Restricted.SubRefute bank4 0x318c00 3 := rebase z42 (by decide +kernel) (by decide)
private theorem n51 : Restricted.SubRefute bank4 0x1398000 3 := rebase z48 (by decide +kernel) (by decide)
def jn49 : Job := ⟨0x139cc00, 0x128cc00, 0x3fff, 0x820, 0x7df, 3, [(0x318c00,4), (0x1398000,4)], [inputWord 0x98000 0x3c0 0x1555 0x0 0x0, inputWord 0x108400 0xc3 0x2aaa 0x0 0x0, inputWord 0x210800 0xc0c 0x1555 0x0 0x0, inputWord 0x1300000 0x3c00 0x2aaa 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n49 : Restricted.SubRefute bank4 0x139cc00 3 := Restricted.jobWith bank4 jn49 [] (by decide +kernel) (ball_cons n50 (ball_cons n51 ball_nil)) ball_nil (by decide +kernel)
private theorem n53 : Restricted.SubRefute bank4 0x318003 3 := rebase z253 (by decide +kernel) (by decide)
def jn52 : Job := ⟨0x318c03, 0x208c03, 0xfff, 0x820, 0x7df, 3, [(0x318003,4), (0x318c00,4)], [inputWord 0x3 0xf 0x0 0x40 0x0, inputWord 0x18000 0x300 0x555 0x0 0x0, inputWord 0x108401 0x333 0xaaa 0x0 0x0, inputWord 0x210802 0xccc 0x555 0x0 0x0, inputWord 0x300000 0xc00 0xaaa 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n52 : Restricted.SubRefute bank4 0x318c03 3 := Restricted.jobWith bank4 jn52 [] (by decide +kernel) (ball_cons n53 (ball_cons n50 ball_nil)) ball_nil (by decide +kernel)
def jn47 : Job := ⟨0x139cc13, 0x128cc03, 0x7ffffff, 0x820820820820820820820820, 0x8e38e38e28a28a28a28a1861, 7, [(0x9cc13,6), (0x1304c13,6), (0x1398013,6), (0x118c411,5), (0x1294812,5), (0x94812,5), (0x98013,5), (0x1104411,5), (0x1188011,5), (0x1290012,5), (0x1300013,5), (0x139cc00,4), (0x318c03,4), (0x318003,4), (0x318c00,4), (0x1398000,4)], [inputWord 0x13 0x3f 0x1249249 0x41000040000000000000000 0x0, inputWord 0x98000 0x1f8000 0x2492492 0x1000040000000040 0x0, inputWord 0x108401 0x381c7 0x4924924 0x40000041000000 0x0, inputWord 0x210802 0xe00e38 0x2492492 0x1040000040000 0x0, inputWord 0x1300000 0x7e00000 0x4924924 0x1040000001 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n47 : Restricted.SubRefute bank4 0x139cc13 7 := Restricted.jobWith bank4 jn47 [] (by decide +kernel) (ball_cons n10 (ball_cons n42 (ball_cons n48 (ball_cons n29 (ball_cons n37 (ball_cons n5 (ball_cons n17 (ball_cons n21 (ball_cons n30 (ball_cons n38 (ball_cons n46 (ball_cons n49 (ball_cons n52 (ball_cons n53 (ball_cons n50 (ball_cons n51 ball_nil)))))))))))))))) ball_nil (by decide +kernel)
private theorem n55 : Restricted.SubRefute bank4 0x739c00 5 := rebase z16 (by decide +kernel) (by decide)
private theorem n57 : Restricted.SubRefute bank4 0x738000 3 := rebase z47 (by decide +kernel) (by decide)
def jn56 : Job := ⟨0x17b8000, 0x16a8000, 0xfff, 0x820, 0x7df, 3, [(0x738000,4), (0x1398000,4)], [inputWord 0xb8000 0x3f 0x555 0x0 0x0, inputWord 0x108000 0x3 0xaaa 0x0 0x0, inputWord 0x210000 0xc0 0x555 0x0 0x0, inputWord 0x420000 0x30c 0x0 0x40 0x0, inputWord 0x1700000 0xfc0 0xaaa 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n56 : Restricted.SubRefute bank4 0x17b8000 3 := Restricted.jobWith bank4 jn56 [] (by decide +kernel) (ball_cons n57 (ball_cons n51 ball_nil)) ball_nil (by decide +kernel)
def jn54 : Job := ⟨0x17bdc00, 0x16acc00, 0x7ffffff, 0x820820820820820820820820, 0x8e38e38e28a28a28a28a1861, 7, [(0x739c00,6), (0x15ad400,6), (0x16b5800,6), (0xbdc00,5), (0x1705c00,5), (0x39c00,5), (0xb5800,5), (0x529400,5), (0x631800,5), (0x701c00,5), (0x1505400,5), (0x139cc00,4), (0x17b8000,4), (0x318c00,4), (0x738000,4), (0x1398000,4)], [inputWord 0xb8000 0x3fe00 0x2492492 0x1040000001000000 0x0, inputWord 0x108400 0xe07 0x4924924 0x1001000001000 0x0, inputWord 0x210800 0x1c0038 0x2492492 0x1000040000000040 0x0, inputWord 0x421000 0xe07000 0x1249249 0x40040040000000000000000 0x0, inputWord 0x1700000 0x7fc0000 0x4924924 0x1040040000 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n54 : Restricted.SubRefute bank4 0x17bdc00 7 := Restricted.jobWith bank4 jn54 [] (by decide +kernel) (ball_cons n55 (ball_cons n26 (ball_cons n35 (ball_cons n14 (ball_cons n44 (ball_cons n15 (ball_cons n8 (ball_cons n31 (ball_cons n39 (ball_cons n45 (ball_cons n24 (ball_cons n49 (ball_cons n56 (ball_cons n50 (ball_cons n57 (ball_cons n51 ball_nil)))))))))))))))) ball_nil (by decide +kernel)
private theorem n58 : Restricted.SubRefute bank4 0x739c07 6 := rebase z185 (by decide +kernel) (by decide)
private theorem n59 : Restricted.SubRefute bank4 0x17b8017 6 := rebase z679 (by decide +kernel) (by decide)
def jn0 : Job := ⟨0x17bdc17, 0x16acc07, 0xffffffffffff, 0x820820820820820, 0x8e38a28a2861861, 10, [(0xbdc17,9), (0x15ad415,9), (0x16b5816,9), (0x1705c17,9), (0x139cc13,8), (0x17bdc00,8), (0xb5816,8), (0x1505415,8), (0x739c07,7), (0x17b8017,7)], [inputWord 0x17 0xfff 0x111111111111 0x40000000 0x0, inputWord 0xb8000 0xfff000000 0x444444444444 0x40000040000 0x0, inputWord 0x108401 0xf00f00f 0x888888888888 0x1000001000 0x0, inputWord 0x210802 0xf0000f00f0 0x444444444444 0x40000000040 0x0, inputWord 0x421004 0xf00f0000f00 0x222222222222 0x1000000 0x0, inputWord 0x1700000 0xfff000000000 0x888888888888 0x1000000001 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n0 : Restricted.SubRefute bank4 0x17bdc17 10 := Restricted.jobWith bank4 jn0 [] (by decide +kernel) (ball_cons n1 (ball_cons n18 (ball_cons n32 (ball_cons n40 (ball_cons n47 (ball_cons n54 (ball_cons n2 (ball_cons n19 (ball_cons n58 (ball_cons n59 ball_nil)))))))))) ball_nil (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem result4cut : Restricted.SubRefute bank4 0x17bdc17 10 := n0
end PEqualNP.Outside.V_meta_124005__k12.Fixed4cut

namespace PEqualNP.Outside.V_meta_124005__k12.Cover
open PEqualNP.Outside.V_meta_124005__k12.Grid
open PEqualNP.Outside.V_meta_124005__k12
def bank0 : List Nat := [31, 1015808, 32505856, 2164802, 4329604, 8659208, 17318416]
def job0 : Job := ⟨0x1fffc1f, 0x16acc0f, 0x7ffffffffffffffffffffff, 0x20, 0x20, 11, [(0x17bdc17,11)], [inputWord 0x1f 0xfffffff 0x1020408102040810204081 0x0 0x0, inputWord 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x0 0x0, inputWord 0x210802 0x1fc0000003f800003f80 0x8102040810204081020408 0x0 0x0, inputWord 0x421004 0xfe0007f000000001fc000 0x2040810204081020408102 0x0 0x0, inputWord 0x842008 0xfe00000 0x54a952a54a952a54a952a54 0x1 0x0, inputWord 0x1084010 0x7f0003f8001fc0000000000 0x1020408102040810204081 0x0 0x0, inputWord 0x1f00000 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x0 0x0]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem stock0_impossible : Restricted.SubRefute bank0 0x1fffc1f 11 := Restricted.jobWith bank0 job0 [] (by decide +kernel) (ball_cons Fixed0cut.result0cut ball_nil) ball_nil (by decide +kernel)
def bank1 : List Nat := [31, 1015808, 32505856, 1082401, 4329604, 8659208, 17318416]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cut1 : Restricted.SubRefute bank1 0x17bdc17 10 := transportWord Fixed0cut.result0cut 0xc4ef2b4690abd6a31420 8 (by decide +kernel)
def job1 : Job := ⟨0x1fffc1f, 0x16acc0f, 0x7ffffffffffffffffffffff, 0x20, 0x20, 11, [(0x17bdc17,11)], [inputWord 0x1f 0xfffffff 0x1020408102040810204081 0x0 0x0, inputWord 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x0 0x0, inputWord 0x108401 0xfe0007f000007f 0x20408102040810204081020 0x0 0x0, inputWord 0x421004 0xfe0007f000000001fc000 0x2040810204081020408102 0x0 0x0, inputWord 0x842008 0xfe00000 0x54a952a54a952a54a952a54 0x1 0x0, inputWord 0x1084010 0x7f0003f8001fc0000000000 0x1020408102040810204081 0x0 0x0, inputWord 0x1f00000 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x0 0x0]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem stock1_impossible : Restricted.SubRefute bank1 0x1fffc1f 11 := Restricted.jobWith bank1 job1 [] (by decide +kernel) (ball_cons cut1 ball_nil) ball_nil (by decide +kernel)
def bank4 : List Nat := [31, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208]
def job4 : Job := ⟨0x1fffc1f, 0x16acc0f, 0x7ffffffffffffffffffffff, 0x20, 0x20, 11, [(0x17bdc17,11)], [inputWord 0x1f 0xfffffff 0x1020408102040810204081 0x0 0x0, inputWord 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x0 0x0, inputWord 0x108401 0xfe0007f000007f 0x20408102040810204081020 0x0 0x0, inputWord 0x210802 0x1fc0000003f800003f80 0x8102040810204081020408 0x0 0x0, inputWord 0x421004 0xfe0007f000000001fc000 0x2040810204081020408102 0x0 0x0, inputWord 0x842008 0xfe00000 0x54a952a54a952a54a952a54 0x1 0x0, inputWord 0x1f00000 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x0 0x0]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem stock4_impossible : Restricted.SubRefute bank4 0x1fffc1f 11 := Restricted.jobWith bank4 job4 [] (by decide +kernel) (ball_cons Fixed4cut.result4cut ball_nil) ball_nil (by decide +kernel)
end PEqualNP.Outside.V_meta_124005__k12.Cover

namespace PEqualNP.Outside.V_meta_124005__k12.Fixed3full
open PEqualNP.Outside.V_meta_124005__k12.Grid

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rebase {b old : List Nat} {M k k' : Nat} (h : Restricted.SubRefute old M k')
   (sub : Restricted.avM b M ⊆ Restricted.avM old M) (le : k ≤ k') : Restricted.SubRefute b M k :=
  fun built => h (build_mono (build_subset built sub) le)
def bank3 : List Nat := [31, 1015808, 32505856, 1082401, 2164802, 4329604, 17318416]
private theorem n1 : Restricted.SubRefute bank3 0x17bdc17 9 := rebase z172 (by decide +kernel) (by decide)
private theorem n4 : Restricted.SubRefute bank3 0x739c00 5 := rebase z16 (by decide +kernel) (by decide)
private theorem n5 : Restricted.SubRefute bank3 0xb5ac00 4 := rebase z121 (by decide +kernel) (by decide)
private theorem n6 : Restricted.SubRefute bank3 0xd6b400 4 := rebase z123 (by decide +kernel) (by decide)
private theorem n7 : Restricted.SubRefute bank3 0xe73800 4 := rebase z124 (by decide +kernel) (by decide)
private theorem n9 : Restricted.SubRefute bank3 0x39c00 4 := rebase z226 (by decide +kernel) (by decide)
def jn10 : Job := ⟨0x73800, 0x20800, 0xff, 0x0, 0x0, 3, [], [inputWord 0x10800 0xf 0x44 0x0 0x0, inputWord 0x21000 0xf0 0x11 0x0 0x0, inputWord 0x70000 0xf0 0xcc 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n10 : Restricted.SubRefute bank3 0x73800 3 := Restricted.jobWith bank3 jn10 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)
private theorem n11 : Restricted.SubRefute bank3 0x5ac00 2 := rebase z274 (by decide +kernel) (by decide)
def jn8 : Job := ⟨0x7bc00, 0x28c00, 0xffff, 0x20820, 0x2181f, 4, [(0x39c00,5), (0x73800,4), (0x5ac00,3)], [inputWord 0x8400 0xf0f 0x0 0x40 0x0, inputWord 0x10800 0xf0 0x4444 0x0 0x0, inputWord 0x21000 0xf000 0x1111 0x1000 0x0, inputWord 0x78000 0xff00 0xcccc 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n8 : Restricted.SubRefute bank3 0x7bc00 4 := Restricted.jobWith bank3 jn8 [] (by decide +kernel) (ball_cons n9 (ball_cons n10 (ball_cons n11 ball_nil))) ball_nil (by decide +kernel)
private theorem n13 : Restricted.SubRefute bank3 0x701c00 4 := rebase z232 (by decide +kernel) (by decide)
def jn14 : Job := ⟨0xd03400, 0x400400, 0xff, 0x0, 0x0, 3, [], [inputWord 0x100400 0xf 0x44 0x0 0x0, inputWord 0x401000 0xf0 0x11 0x0 0x0, inputWord 0xd00000 0xf0 0xcc 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n14 : Restricted.SubRefute bank3 0xd03400 3 := Restricted.jobWith bank3 jn14 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)
private theorem n15 : Restricted.SubRefute bank3 0xb02c00 2 := rebase z277 (by decide +kernel) (by decide)
def jn12 : Job := ⟨0xf03c00, 0x600c00, 0xffff, 0x20820, 0x2181f, 4, [(0x701c00,5), (0xd03400,4), (0xb02c00,3)], [inputWord 0x100400 0xf 0x4444 0x0 0x0, inputWord 0x200800 0xff0 0x0 0x40 0x0, inputWord 0x401000 0xf000 0x1111 0x1000 0x0, inputWord 0xf00000 0xff00 0xcccc 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n12 : Restricted.SubRefute bank3 0xf03c00 4 := Restricted.jobWith bank3 jn12 [] (by decide +kernel) (ball_cons n13 (ball_cons n14 (ball_cons n15 ball_nil))) ball_nil (by decide +kernel)
private theorem n16 : Restricted.SubRefute bank3 0x529400 4 := rebase z230 (by decide +kernel) (by decide)
private theorem n17 : Restricted.SubRefute bank3 0x631800 4 := rebase z231 (by decide +kernel) (by decide)
private theorem n19 : Restricted.SubRefute bank3 0x738000 3 := rebase z47 (by decide +kernel) (by decide)
def jn20 : Job := ⟨0xb58000, 0x208000, 0xff, 0x0, 0x0, 2, [], [inputWord 0x58000 0xf 0x33 0x0 0x0, inputWord 0x108000 0xf 0x44 0x0 0x0, inputWord 0x210000 0xf0 0x11 0x0 0x0, inputWord 0xb00000 0xf0 0xcc 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n20 : Restricted.SubRefute bank3 0xb58000 2 := Restricted.jobWith bank3 jn20 [] (by decide +kernel) ball_nil ball_nil (by decide +kernel)
def jn18 : Job := ⟨0xf78000, 0x628000, 0xffff, 0x820, 0x81f, 3, [(0x738000,4), (0xb58000,3)], [inputWord 0x78000 0xff 0x3333 0x0 0x0, inputWord 0x108000 0xf 0x4444 0x0 0x0, inputWord 0x210000 0xf00 0x1111 0x0 0x0, inputWord 0x420000 0xf0f0 0x0 0x40 0x0, inputWord 0xf00000 0xff00 0xcccc 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n18 : Restricted.SubRefute bank3 0xf78000 3 := Restricted.jobWith bank3 jn18 [] (by decide +kernel) (ball_cons n19 (ball_cons n20 ball_nil)) ball_nil (by decide +kernel)
private theorem n21 : Restricted.SubRefute bank3 0x318c00 3 := rebase z42 (by decide +kernel) (by decide)
def jn3 : Job := ⟨0xf7bc00, 0x628c00, 0xfffffffff, 0x20820820820820820820820, 0x238e38e38a28a28a28a28a1, 7, [(0x739c00,6), (0xb5ac00,5), (0xd6b400,5), (0xe73800,5), (0x7bc00,5), (0xf03c00,5), (0x39c00,5), (0x529400,5), (0x631800,5), (0x701c00,5), (0xf78000,4), (0x73800,4), (0x318c00,4), (0x738000,4), (0xd03400,4)], [inputWord 0x78000 0xfff000 0x30c30c30c 0x1000000040000040000000 0x0, inputWord 0x108400 0x3f03f 0x410410410 0x40001000000040000 0x0, inputWord 0x210800 0x3f000fc0 0x104104104 0x1000000000040000001000 0x0, inputWord 0x421000 0xfc0fc0000 0x41041041 0x1000000000000000040 0x0, inputWord 0xf00000 0xfff000000 0xc30c30c30 0x40000001001000000 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n3 : Restricted.SubRefute bank3 0xf7bc00 7 := Restricted.jobWith bank3 jn3 [] (by decide +kernel) (ball_cons n4 (ball_cons n5 (ball_cons n6 (ball_cons n7 (ball_cons n8 (ball_cons n12 (ball_cons n9 (ball_cons n16 (ball_cons n17 (ball_cons n13 (ball_cons n18 (ball_cons n10 (ball_cons n21 (ball_cons n19 (ball_cons n14 ball_nil))))))))))))))) ball_nil (by decide +kernel)
private theorem n22 : Restricted.SubRefute bank3 0x739c07 6 := rebase z185 (by decide +kernel) (by decide)
private theorem n24 : Restricted.SubRefute bank3 0x39c07 5 := rebase z201 (by decide +kernel) (by decide)
private theorem n26 : Restricted.SubRefute bank3 0x31806 4 := rebase z225 (by decide +kernel) (by decide)
private theorem n27 : Restricted.SubRefute bank3 0x5280a 2 := rebase z273 (by decide +kernel) (by decide)
def jn25 : Job := ⟨0x7380e, 0x2080e, 0xfffff, 0x20820, 0x2181f, 4, [(0x31806,5), (0x73800,4), (0x5280a,3)], [inputWord 0xe 0xfff 0x0 0x40 0x0, inputWord 0x10802 0xf00f 0x44444 0x0 0x0, inputWord 0x21004 0xf00f0 0x11111 0x1000 0x0, inputWord 0x70000 0xf0000 0xccccc 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n25 : Restricted.SubRefute bank3 0x7380e 4 := Restricted.jobWith bank3 jn25 [] (by decide +kernel) (ball_cons n26 (ball_cons n10 (ball_cons n27 ball_nil))) ball_nil (by decide +kernel)
private theorem n28 : Restricted.SubRefute bank3 0x5ac0b 3 := rebase z266 (by decide +kernel) (by decide)
private theorem n29 : Restricted.SubRefute bank3 0x6b40d 2 := rebase z284 (by decide +kernel) (by decide)
def jn23 : Job := ⟨0x7bc0f, 0x28c0f, 0xffffffff, 0x820820820820820, 0x8a28a186082081f, 5, [(0x39c07,6), (0x7380e,5), (0x7bc00,5), (0x31806,5), (0x39c00,5), (0x5ac0b,4), (0x73800,4), (0x6b40d,3), (0x5280a,3), (0x5ac00,3)], [inputWord 0xf 0xffff 0x0 0x40001001001000 0x0, inputWord 0x8401 0xf0f000f 0x0 0x1001000040040 0x0, inputWord 0x10802 0xf000f0 0x44444444 0x40000000000 0x0, inputWord 0x21004 0xf0000f00 0x11111111 0x41000040000000 0x0, inputWord 0x78000 0xff000000 0xcccccccc 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n23 : Restricted.SubRefute bank3 0x7bc0f 5 := Restricted.jobWith bank3 jn23 [] (by decide +kernel) (ball_cons n24 (ball_cons n25 (ball_cons n8 (ball_cons n26 (ball_cons n9 (ball_cons n28 (ball_cons n10 (ball_cons n29 (ball_cons n27 (ball_cons n11 ball_nil)))))))))) ball_nil (by decide +kernel)
private theorem n30 : Restricted.SubRefute bank3 0xb5ac0b 5 := rebase z220 (by decide +kernel) (by decide)
private theorem n31 : Restricted.SubRefute bank3 0xd6b40d 5 := rebase z527 (by decide +kernel) (by decide)
private theorem n32 : Restricted.SubRefute bank3 0xe7380e 5 := rebase z393 (by decide +kernel) (by decide)
private theorem n34 : Restricted.SubRefute bank3 0x701c07 5 := rebase z206 (by decide +kernel) (by decide)
private theorem n36 : Restricted.SubRefute bank3 0x501405 4 := rebase z229 (by decide +kernel) (by decide)
private theorem n37 : Restricted.SubRefute bank3 0x902409 2 := rebase z276 (by decide +kernel) (by decide)
def jn35 : Job := ⟨0xd0340d, 0x40040d, 0xfffff, 0x20820, 0x2181f, 4, [(0x501405,5), (0xd03400,4), (0x902409,3)], [inputWord 0xd 0xfff 0x0 0x40 0x0, inputWord 0x100401 0xf00f 0x44444 0x0 0x0, inputWord 0x401004 0xf00f0 0x11111 0x1000 0x0, inputWord 0xd00000 0xf0000 0xccccc 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n35 : Restricted.SubRefute bank3 0xd0340d 4 := Restricted.jobWith bank3 jn35 [] (by decide +kernel) (ball_cons n36 (ball_cons n14 (ball_cons n37 ball_nil))) ball_nil (by decide +kernel)
private theorem n38 : Restricted.SubRefute bank3 0xb02c0b 3 := rebase z267 (by decide +kernel) (by decide)
private theorem n39 : Restricted.SubRefute bank3 0xe0380e 2 := rebase z286 (by decide +kernel) (by decide)
def jn33 : Job := ⟨0xf03c0f, 0x600c0f, 0xffffffff, 0x820820820820820, 0x8a28a186082081f, 5, [(0x701c07,6), (0xd0340d,5), (0xf03c00,5), (0x501405,5), (0x701c00,5), (0xb02c0b,4), (0xd03400,4), (0xe0380e,3), (0x902409,3), (0xb02c00,3)], [inputWord 0xf 0xffff 0x0 0x40001001001000 0x0, inputWord 0x100401 0xf000f 0x44444444 0x40000000000 0x0, inputWord 0x200802 0xff000f0 0x0 0x1001000040040 0x0, inputWord 0x401004 0xf0000f00 0x11111111 0x41000040000000 0x0, inputWord 0xf00000 0xff000000 0xcccccccc 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n33 : Restricted.SubRefute bank3 0xf03c0f 5 := Restricted.jobWith bank3 jn33 [] (by decide +kernel) (ball_cons n34 (ball_cons n35 (ball_cons n12 (ball_cons n36 (ball_cons n13 (ball_cons n38 (ball_cons n14 (ball_cons n39 (ball_cons n37 (ball_cons n15 ball_nil)))))))))) ball_nil (by decide +kernel)
private theorem n40 : Restricted.SubRefute bank3 0x529405 5 := rebase z198 (by decide +kernel) (by decide)
private theorem n41 : Restricted.SubRefute bank3 0x631806 5 := rebase z199 (by decide +kernel) (by decide)
private theorem n42 : Restricted.SubRefute bank3 0xf7800f 4 := rebase z242 (by decide +kernel) (by decide)
def jn2 : Job := ⟨0xf7bc0f, 0x628c0f, 0xfffffffffffffff, 0x820820820820820820820820820820820820820, 0x8e38e38e38e38e38e38e38a28a28a28a28a2860, 8, [(0xf7bc00,8), (0x739c07,7), (0x7bc0f,6), (0xb5ac0b,6), (0xd6b40d,6), (0xe7380e,6), (0xf03c0f,6), (0x39c07,6), (0x701c07,6), (0x739c00,6), (0x529405,6), (0x631806,6), (0xf7800f,5), (0x7380e,5), (0xb5ac00,5), (0xd0340d,5), (0xd6b400,5), (0xe73800,5), (0x7bc00,5), (0xf03c00,5), (0x31806,5), (0x39c00,5), (0x501405,5), (0x529400,5), (0x631800,5), (0x701c00,5)], [inputWord 0xf 0xffffff 0x0 0x41040040041041001000000040000000000001 0x0, inputWord 0x78000 0xfff000000000 0x30c30c30c30c30c 0x40001000040000040000000001001000000000 0x0, inputWord 0x108401 0x3f03f00003f 0x410410410410410 0x1000001000040000040040000000040000000 0x0, inputWord 0x210802 0x3f000fc0000fc0 0x104104104104104 0x41000000001040000001000000001000000 0x0, inputWord 0x421004 0xfc0fc000003f000 0x41041041041041 0x1000000000000000040000 0x0, inputWord 0xf00000 0xfff000000000000 0xc30c30c30c30c30 0x41001000000040000000040000001000 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n2 : Restricted.SubRefute bank3 0xf7bc0f 8 := Restricted.jobWith bank3 jn2 [] (by decide +kernel) (ball_cons n3 (ball_cons n22 (ball_cons n23 (ball_cons n30 (ball_cons n31 (ball_cons n32 (ball_cons n33 (ball_cons n24 (ball_cons n34 (ball_cons n4 (ball_cons n40 (ball_cons n41 (ball_cons n42 (ball_cons n25 (ball_cons n5 (ball_cons n35 (ball_cons n6 (ball_cons n7 (ball_cons n8 (ball_cons n12 (ball_cons n26 (ball_cons n9 (ball_cons n36 (ball_cons n16 (ball_cons n17 (ball_cons n13 ball_nil)))))))))))))))))))))))))) ball_nil (by decide +kernel)
private theorem n43 : Restricted.SubRefute bank3 0x1bdec1b 8 := rebase z173 (by decide +kernel) (by decide)
private theorem n44 : Restricted.SubRefute bank3 0x1def41d 8 := rebase z174 (by decide +kernel) (by decide)
private theorem n45 : Restricted.SubRefute bank3 0x1ef781e 8 := rebase z175 (by decide +kernel) (by decide)
private theorem n46 : Restricted.SubRefute bank3 0xffc1f 8 := rebase z494 (by decide +kernel) (by decide)
private theorem n47 : Restricted.SubRefute bank3 0x1f07c1f 8 := rebase z495 (by decide +kernel) (by decide)
private theorem n48 : Restricted.SubRefute bank3 0x1ff801f 8 := rebase z496 (by decide +kernel) (by decide)
private theorem n50 : Restricted.SubRefute bank3 0x17bdc00 6 := rebase z190 (by decide +kernel) (by decide)
private theorem n51 : Restricted.SubRefute bank3 0x1bdec00 5 := rebase z529 (by decide +kernel) (by decide)
private theorem n52 : Restricted.SubRefute bank3 0x1def400 5 := rebase z530 (by decide +kernel) (by decide)
private theorem n53 : Restricted.SubRefute bank3 0x1ef7800 5 := rebase z531 (by decide +kernel) (by decide)
private theorem n54 : Restricted.SubRefute bank3 0xffc00 5 := rebase z218 (by decide +kernel) (by decide)
private theorem n55 : Restricted.SubRefute bank3 0x1f07c00 5 := rebase z219 (by decide +kernel) (by decide)
private theorem n56 : Restricted.SubRefute bank3 0x15ad400 5 := rebase z210 (by decide +kernel) (by decide)
private theorem n57 : Restricted.SubRefute bank3 0x16b5800 5 := rebase z212 (by decide +kernel) (by decide)
private theorem n58 : Restricted.SubRefute bank3 0x1ff8000 4 := rebase z127 (by decide +kernel) (by decide)
private theorem n60 : Restricted.SubRefute bank3 0xb5800 4 := rebase z228 (by decide +kernel) (by decide)
def jn59 : Job := ⟨0xbdc00, 0xacc00, 0xfff, 0x820, 0x7df, 4, [(0x39c00,5), (0xb5800,5)], [inputWord 0x8400 0xc3 0x0 0x40 0x0, inputWord 0x10800 0xc 0xaaa 0x0 0x0, inputWord 0x21000 0x300 0x555 0x0 0x0, inputWord 0x84000 0xc30 0x0 0x1 0x0, inputWord 0xb8000 0xfc0 0xaaa 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n59 : Restricted.SubRefute bank3 0xbdc00 4 := Restricted.jobWith bank3 jn59 [] (by decide +kernel) (ball_cons n9 (ball_cons n60 ball_nil)) ball_nil (by decide +kernel)
private theorem n62 : Restricted.SubRefute bank3 0xd6800 2 := rebase z275 (by decide +kernel) (by decide)
def jn61 : Job := ⟨0xf7800, 0xa4800, 0xffff, 0x20820, 0x2181f, 4, [(0xb5800,5), (0x73800,4), (0xd6800,3)], [inputWord 0x10800 0xf 0x4444 0x0 0x0, inputWord 0x21000 0xf00 0x1111 0x1000 0x0, inputWord 0x84000 0xf0f0 0x0 0x40 0x0, inputWord 0xf0000 0xff00 0xcccc 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n61 : Restricted.SubRefute bank3 0xf7800 4 := Restricted.jobWith bank3 jn61 [] (by decide +kernel) (ball_cons n60 (ball_cons n10 (ball_cons n62 ball_nil))) ball_nil (by decide +kernel)
private theorem n64 : Restricted.SubRefute bank3 0x1505400 4 := rebase z234 (by decide +kernel) (by decide)
def jn63 : Job := ⟨0x1705c00, 0x1604c00, 0xfff, 0x820, 0x7df, 4, [(0x701c00,5), (0x1505400,5)], [inputWord 0x100400 0x3 0xaaa 0x0 0x0, inputWord 0x200800 0xcc 0x0 0x40 0x0, inputWord 0x401000 0x300 0x555 0x0 0x0, inputWord 0x1004000 0xc30 0x0 0x1 0x0, inputWord 0x1700000 0xfc0 0xaaa 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n63 : Restricted.SubRefute bank3 0x1705c00 4 := Restricted.jobWith bank3 jn63 [] (by decide +kernel) (ball_cons n13 (ball_cons n64 ball_nil)) ball_nil (by decide +kernel)
private theorem n66 : Restricted.SubRefute bank3 0x1906400 2 := rebase z278 (by decide +kernel) (by decide)
def jn65 : Job := ⟨0x1d07400, 0x1404400, 0xffff, 0x20820, 0x2181f, 4, [(0x1505400,5), (0xd03400,4), (0x1906400,3)], [inputWord 0x100400 0xf 0x4444 0x0 0x0, inputWord 0x401000 0xf00 0x1111 0x1000 0x0, inputWord 0x1004000 0xf0f0 0x0 0x40 0x0, inputWord 0x1d00000 0xff00 0xcccc 0x0 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n65 : Restricted.SubRefute bank3 0x1d07400 4 := Restricted.jobWith bank3 jn65 [] (by decide +kernel) (ball_cons n64 (ball_cons n14 (ball_cons n66 ball_nil))) ball_nil (by decide +kernel)
def jn49 : Job := ⟨0x1fffc00, 0x16acc00, 0x3fffffffffffff, 0x820820820820820820820820820820820820820, 0x8e38e38e38e38e38e38e38e38a28a28a28a2860, 8, [(0xf7bc00,8), (0x17bdc00,7), (0x1bdec00,6), (0x1def400,6), (0x1ef7800,6), (0xffc00,6), (0x1f07c00,6), (0x739c00,6), (0x15ad400,6), (0x16b5800,6), (0x1ff8000,5), (0xb5ac00,5), (0xd6b400,5), (0xe73800,5), (0x7bc00,5), (0xbdc00,5), (0xf7800,5), (0xf03c00,5), (0x1705c00,5), (0x1d07400,5), (0x39c00,5), (0xb5800,5), (0x529400,5), (0x631800,5), (0x701c00,5), (0x1505400,5)], [inputWord 0xf8000 0xffffc0000 0xc30c30c30c30c 0x41000000041040000000000000001000000000 0x0, inputWord 0x108400 0xfc003f 0x10410410410410 0x40040000001000040000040000001000000 0x0, inputWord 0x210800 0x3f000000fc0 0x4104104104104 0x40001000040000000001000001000000040000 0x0, inputWord 0x421000 0xfc003f000000 0x1041041041041 0x40000000000001000 0x0, inputWord 0x1084000 0x3f000fc003f000 0x0 0x1041001000040001041040000040000000001 0x0, inputWord 0x1f00000 0x3ffff000000000 0x30c30c30c30c30 0x41000001041000000000000040000000 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem n49 : Restricted.SubRefute bank3 0x1fffc00 8 := Restricted.jobWith bank3 jn49 [] (by decide +kernel) (ball_cons n3 (ball_cons n50 (ball_cons n51 (ball_cons n52 (ball_cons n53 (ball_cons n54 (ball_cons n55 (ball_cons n4 (ball_cons n56 (ball_cons n57 (ball_cons n58 (ball_cons n5 (ball_cons n6 (ball_cons n7 (ball_cons n8 (ball_cons n59 (ball_cons n61 (ball_cons n12 (ball_cons n63 (ball_cons n65 (ball_cons n9 (ball_cons n60 (ball_cons n16 (ball_cons n17 (ball_cons n13 (ball_cons n64 ball_nil)))))))))))))))))))))))))) ball_nil (by decide +kernel)
private theorem n67 : Restricted.SubRefute bank3 0xf781e 7 := rebase z500 (by decide +kernel) (by decide)
private theorem n68 : Restricted.SubRefute bank3 0x1bd801b 7 := rebase z501 (by decide +kernel) (by decide)
private theorem n69 : Restricted.SubRefute bank3 0x1d0741d 7 := rebase z502 (by decide +kernel) (by decide)
def jn0 : Job := ⟨0x1fffc1f, 0x16acc0f, 0x7ffffffffffffffffffffff, 0x20820820820820820820, 0x238e38e28a28a28a28a1, 11, [(0x17bdc17,10), (0xf7bc0f,9), (0x1bdec1b,9), (0x1def41d,9), (0x1ef781e,9), (0xffc1f,9), (0x1f07c1f,9), (0x1ff801f,9), (0x1fffc00,9), (0xf781e,8), (0xf7bc00,8), (0x1bd801b,8), (0x1d0741d,8)], [inputWord 0x1f 0xfffffff 0x1020408102040810204081 0x1001000000000000 0x0, inputWord 0xf8000 0x3ffffe000000000000 0x183060c183060c183060c18 0x1000000001000000000 0x0, inputWord 0x108401 0xfe0007f000007f 0x20408102040810204081020 0x40000001000000 0x0, inputWord 0x210802 0x1fc0000003f800003f80 0x8102040810204081020408 0x1000000000000040000 0x0, inputWord 0x421004 0xfe0007f000000001fc000 0x2040810204081020408102 0x40000000000001000 0x0, inputWord 0x1084010 0x7f0003f8001fc0000000000 0x1020408102040810204081 0x1000000000000040 0x0, inputWord 0x1f00000 0x7ffffc00000000000000000 0x60c183060c183060c183060 0x40000040000000 0x0]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem enough : ∀ p ∈ jn0.minors, Restricted.SubRefute bank3 p.1 (p.2-1) := (ball_cons n1 (ball_cons n2 (ball_cons n43 (ball_cons n44 (ball_cons n45 (ball_cons n46 (ball_cons n47 (ball_cons n48 (ball_cons n49 (ball_cons n67 (ball_cons n3 (ball_cons n68 (ball_cons n69 ball_nil)))))))))))))
end PEqualNP.Outside.V_meta_124005__k12.Fixed3full

namespace PEqualNP.Outside.V_meta_124005__k12.Fixed3full
open PEqualNP.Outside.V_meta_124005__k12.Grid
def cut (q : ℕ) (s : St) := !noptF jn0.mask jn0.target (jn0.mask ^^^ jn0.target) jn0.pairMask jn0.guard q s.ls s.pz s.ws

lemma splitLeaf {q : Nat} {w : St} (goal : isGoalW jn0.target w.ws = false)
    (child : (kidsL jn0.mask jn0.pairMask jn0.guard (q+2) w).all (cut (q+2)) = true) : cut (q+3) w = true := by
  have all : [w].all (cut (q+3)) = true := by
    exact expand_refute jn0.mask jn0.target (jn0.mask ^^^ jn0.target) jn0.pairMask jn0.guard q [w] (by simp [goal]) (by
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact child)
  exact List.all_eq_true.mp all w (by simp)
private def forceWord (w : W) (k : W → Bool) : Bool :=
  match w with
  | ⟨tt,lo,hi,s0,s1,a,b,c⟩ =>
    st tt fun tt => st lo fun lo => st hi fun hi => st s0 fun s0 => st s1 fun s1 =>
    st a fun a => st b fun b => st c fun c => k ⟨tt,lo,hi,s0,s1,a,b,c⟩

private lemma forceWord_eq (w : W) (k : W → Bool) : forceWord w k = k w := by
  cases w
  simp only [forceWord, st_eq]

private def forceWords : List W → (List W → Bool) → Bool
  | [], k => k []
  | w :: ws, k => forceWord w (fun w => forceWords ws fun ws => k (w :: ws))

private lemma forceWords_eq (ws : List W) (k : List W → Bool) : forceWords ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih => simp only [forceWords, forceWord_eq, ih]

def forceState (s : St) (k : St → Bool) : Bool :=
  match s with
  | ⟨ls, pz, ws⟩ => st ls fun ls => st pz fun pz => forceWords ws fun ws => k ⟨ls,pz,ws⟩

lemma forceState_eq (s : St) (k : St → Bool) : forceState s k = k s := by
  cases s
  simp only [forceState, st_eq, forceWords_eq]

lemma forceAll {L : List St} {k : St → Bool}
    (h : L.all (fun s => forceState s k) = true) : L.all k = true := by
  simpa only [forceState_eq] using h

def certSlice (L : List St) (off len : Nat) : List St := (L.drop off).take len

def SliceFacts (L : List St) (k : St → Bool) : Nat → List Nat → Prop
  | _, [] => True
  | off, len :: lengths =>
    (certSlice L off len).all k = true ∧ SliceFacts L k (off+len) lengths

lemma slicesClose (L : List St) (k : St → Bool) (off : Nat) (lengths : List Nat)
    (enough : L.length ≤ off + lengths.sum) (facts : SliceFacts L k off lengths) :
    (L.drop off).all k = true := by
  induction lengths generalizing off with
  | nil =>
    have hlen : (L.drop off).length = 0 := by
      simp only [List.sum_nil, Nat.add_zero] at enough
      simpa only [List.length_drop] using Nat.sub_eq_zero_of_le enough
    simp [List.eq_nil_of_length_eq_zero hlen]
  | cons len lengths ih =>
    obtain ⟨first, rest⟩ := facts
    have hs : L.length ≤ off + len + lengths.sum := by
      simpa only [List.sum_cons, Nat.add_assoc] using enough
    have tail := ih (off+len) hs rest
    have hj : (L.drop off).drop len = L.drop (off+len) := List.drop_drop
    rw [← List.take_append_drop len (L.drop off), List.all_append, hj, tail]
    simpa only [certSlice, Bool.and_true] using first

lemma slicesFromStart (L : List St) (k : St → Bool) (lengths : List Nat)
    (enough : L.length ≤ lengths.sum) (facts : SliceFacts L k 0 lengths) : L.all k = true :=
  slicesClose L k 0 lengths (by simpa only [Nat.zero_add] using enough) facts

def firstLayer : List St := jn0.roots.flatMap (kidsL jn0.mask jn0.pairMask jn0.guard 10)
def nextState (i : Nat) : St := firstLayer.getD i ⟨0,0,[]⟩
def successors (i : Nat) : List St :=
  kidsL jn0.mask jn0.pairMask jn0.guard 9 (nextState i)
def verifiedCut (q : Nat) (s : St) : Bool := forceState s (cut q)

lemma bySlices (i : Nat) (lens : List Nat)
    (goal : isGoalW jn0.target (nextState i).ws = false)
    (bound : (successors i).length ≤ lens.sum)
    (facts : SliceFacts (successors i) (verifiedCut 9) 0 lens) : cut 10 (nextState i) = true := by
  apply splitLeaf (q := 7) goal
  apply forceAll
  exact slicesFromStart _ _ lens bound facts

lemma terminalByForce (i : Nat) (h : verifiedCut 10 (nextState i) = true) :
    cut 10 (nextState i) = true := by
  simpa only [verifiedCut, forceState_eq] using h
end PEqualNP.Outside.V_meta_124005__k12.Fixed3full

namespace PEqualNP.Outside.V_meta_124005__k12.Fixed3full
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point0 : cut 10 (nextState 0) = true := by
  apply bySlices 0 [8,1,2,4,3,5,12,1] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point1 : cut 10 (nextState 1) = true := by
  apply bySlices 1 [2,1,8,4,7,13] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point2 : cut 10 (nextState 2) = true := by
  apply bySlices 2 [9,7,14] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point3 : cut 10 (nextState 3) = true := by
  apply bySlices 3 [1,1,1,1,1,1,1,3,1,1,1,3,1,1,1,2,1,3,1,1,3,3,4] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point4 : cut 10 (nextState 4) = true := by
  apply bySlices 4 [8,3,2,8,12] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point5 : cut 10 (nextState 5) = true := by
  apply bySlices 5 [3,1,3,3,1,1,1,1,1,1,2,5,7,9] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point6 : cut 10 (nextState 6) = true := by
  apply bySlices 6 [10,6,14] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
end PEqualNP.Outside.V_meta_124005__k12.Fixed3full

namespace PEqualNP.Outside.V_meta_124005__k12.Fixed3full
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point7 : cut 10 (nextState 7) = true := by
  apply bySlices 7 [1,1,1,1,1,1,2,3,1,2,2,1,1,2,1,3,1,4,4,2] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point8 : cut 10 (nextState 8) = true := by
  apply bySlices 8 [6,6,7,10,1] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point9 : cut 10 (nextState 9) = true := by
  apply bySlices 9 [1,2,7,1,1,1,3,3,4,4,10] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point10 : cut 10 (nextState 10) = true := by
  apply bySlices 10 [13,9,6] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point11 : cut 10 (nextState 11) = true := by
  apply bySlices 11 [8,14,1] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point12 : cut 10 (nextState 12) = true := by
  apply bySlices 12 [13,13] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point13 : cut 10 (nextState 13) = true := by
  exact terminalByForce 13 (by decide +kernel)
end PEqualNP.Outside.V_meta_124005__k12.Fixed3full

namespace PEqualNP.Outside.V_meta_124005__k12.Fixed3full
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point14 : cut 10 (nextState 14) = true := by
  exact terminalByForce 14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point15 : cut 10 (nextState 15) = true := by
  exact terminalByForce 15 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point16 : cut 10 (nextState 16) = true := by
  apply bySlices 16 [3,5,1,1,3,1,1,2,4,10,6] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point17 : cut 10 (nextState 17) = true := by
  apply bySlices 17 [7,7,13] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point18 : cut 10 (nextState 18) = true := by
  apply bySlices 18 [1,4,9,15,1] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point19 : cut 10 (nextState 19) = true := by
  exact terminalByForce 19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point20 : cut 10 (nextState 20) = true := by
  apply bySlices 20 [10,3,10,2] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
end PEqualNP.Outside.V_meta_124005__k12.Fixed3full

namespace PEqualNP.Outside.V_meta_124005__k12.Fixed3full
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point21 : cut 10 (nextState 21) = true := by
  exact terminalByForce 21 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point22 : cut 10 (nextState 22) = true := by
  exact terminalByForce 22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point23 : cut 10 (nextState 23) = true := by
  exact terminalByForce 23 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point24 : cut 10 (nextState 24) = true := by
  exact terminalByForce 24 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point25 : cut 10 (nextState 25) = true := by
  apply bySlices 25 [1,5,6,2,8,11] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point26 : cut 10 (nextState 26) = true := by
  apply bySlices 26 [1,9,3,3,11,7] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point27 : cut 10 (nextState 27) = true := by
  apply bySlices 27 [9,11,8] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
end PEqualNP.Outside.V_meta_124005__k12.Fixed3full

namespace PEqualNP.Outside.V_meta_124005__k12.Fixed3full
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point28 : cut 10 (nextState 28) = true := by
  apply bySlices 28 [9,5,12] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point29 : cut 10 (nextState 29) = true := by
  apply bySlices 29 [9,3,1,2,10,12] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point30 : cut 10 (nextState 30) = true := by
  exact terminalByForce 30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point31 : cut 10 (nextState 31) = true := by
  exact terminalByForce 31 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point32 : cut 10 (nextState 32) = true := by
  apply bySlices 32 [10,3,13] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point33 : cut 10 (nextState 33) = true := by
  exact terminalByForce 33 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point34 : cut 10 (nextState 34) = true := by
  exact terminalByForce 34 (by decide +kernel)
end PEqualNP.Outside.V_meta_124005__k12.Fixed3full

namespace PEqualNP.Outside.V_meta_124005__k12.Fixed3full
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point35 : cut 10 (nextState 35) = true := by
  apply bySlices 35 [5,5,6,3,10] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point36 : cut 10 (nextState 36) = true := by
  apply bySlices 36 [2,1,9,4,8,11] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point37 : cut 10 (nextState 37) = true := by
  apply bySlices 37 [17,10] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point38 : cut 10 (nextState 38) = true := by
  apply bySlices 38 [12,10] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point39 : cut 10 (nextState 39) = true := by
  apply bySlices 39 [10,8,7] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point40 : cut 10 (nextState 40) = true := by
  exact terminalByForce 40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point41 : cut 10 (nextState 41) = true := by
  exact terminalByForce 41 (by decide +kernel)
end PEqualNP.Outside.V_meta_124005__k12.Fixed3full

namespace PEqualNP.Outside.V_meta_124005__k12.Fixed3full
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point42 : cut 10 (nextState 42) = true := by
  exact terminalByForce 42 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point43 : cut 10 (nextState 43) = true := by
  apply bySlices 43 [16,9] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point44 : cut 10 (nextState 44) = true := by
  apply bySlices 44 [8,9,5] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point45 : cut 10 (nextState 45) = true := by
  exact terminalByForce 45 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point46 : cut 10 (nextState 46) = true := by
  exact terminalByForce 46 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point47 : cut 10 (nextState 47) = true := by
  apply bySlices 47 [8,1,1] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point48 : cut 10 (nextState 48) = true := by
  exact terminalByForce 48 (by decide +kernel)
end PEqualNP.Outside.V_meta_124005__k12.Fixed3full

namespace PEqualNP.Outside.V_meta_124005__k12.Fixed3full
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point49 : cut 10 (nextState 49) = true := by
  exact terminalByForce 49 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point50 : cut 10 (nextState 50) = true := by
  exact terminalByForce 50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point51 : cut 10 (nextState 51) = true := by
  exact terminalByForce 51 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point52 : cut 10 (nextState 52) = true := by
  exact terminalByForce 52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point53 : cut 10 (nextState 53) = true := by
  exact terminalByForce 53 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point54 : cut 10 (nextState 54) = true := by
  exact terminalByForce 54 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem point55 : cut 10 (nextState 55) = true := by
  apply bySlices 55 [1,3,9,6,10] (by decide +kernel) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel
end PEqualNP.Outside.V_meta_124005__k12.Fixed3full

namespace PEqualNP.Outside.V_meta_124005__k12.Fixed3full
open PEqualNP.Outside.V_meta_124005__k12.Grid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result3full : Restricted.SubRefute bank3 0x1fffc1f 11 := by
  apply Restricted.jobWith bank3 jn0 [] (by decide +kernel) enough ball_nil
  change jn0.roots.all (cut 11) = true
  apply expand_refute jn0.mask jn0.target _ jn0.pairMask jn0.guard 8 jn0.roots (by decide +kernel)
  change (jn0.roots.flatMap (kidsL jn0.mask jn0.pairMask jn0.guard 10)).all (cut 10) = true

  change firstLayer.all (cut 10) = true
  apply List.all_eq_true.mpr
  intro state h
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  have e : nextState i = state := by
    rw [nextState, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, he]
  rw [←e]
  have len : firstLayer.length = 56 := by decide +kernel
  rw [len] at hi
  interval_cases i
  · exact point0
  · exact point1
  · exact point2
  · exact point3
  · exact point4
  · exact point5
  · exact point6
  · exact point7
  · exact point8
  · exact point9
  · exact point10
  · exact point11
  · exact point12
  · exact point13
  · exact point14
  · exact point15
  · exact point16
  · exact point17
  · exact point18
  · exact point19
  · exact point20
  · exact point21
  · exact point22
  · exact point23
  · exact point24
  · exact point25
  · exact point26
  · exact point27
  · exact point28
  · exact point29
  · exact point30
  · exact point31
  · exact point32
  · exact point33
  · exact point34
  · exact point35
  · exact point36
  · exact point37
  · exact point38
  · exact point39
  · exact point40
  · exact point41
  · exact point42
  · exact point43
  · exact point44
  · exact point45
  · exact point46
  · exact point47
  · exact point48
  · exact point49
  · exact point50
  · exact point51
  · exact point52
  · exact point53
  · exact point54
  · exact point55
end PEqualNP.Outside.V_meta_124005__k12.Fixed3full

namespace PEqualNP.Outside.V_meta_124005__k12.Grid

def noTwin005 : Job := {u328 with budget := 11, initial := packedBInit 11 u328.minors}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noTwin005Lanes : ∀ p ∈ noTwin005.minors, Restricted.SubRefute stock1017 p.1 (p.2 - 1) :=
  (ball_cons z172 (ball_cons z173 (ball_cons z174 (ball_cons z175 (ball_cons z176 (ball_cons z177 (ball_cons z178 (ball_cons z179 (ball_cons z180 (ball_cons z181 (ball_cons z182 (ball_cons z183 (ball_cons z184 (ball_cons z185 (ball_cons z186 (ball_cons z187 (ball_cons z188 (ball_cons z189 (ball_cons z190 (ball_cons z191 (ball_cons z192 (ball_cons z193 (ball_cons z194 (ball_cons z195 (ball_cons z196 (ball_cons z197 (ball_cons z198 (ball_cons z199 (ball_cons z200 (ball_cons z201 (ball_cons z202 (ball_cons z203 (ball_cons z204 (ball_cons z205 (ball_cons z206 (ball_cons z207 (ball_cons z208 (ball_cons z209 (ball_cons z210 (ball_cons z211 (ball_cons z212 (ball_cons z213 (ball_cons z214 (ball_cons z215 (ball_cons z216 (ball_cons z217 (ball_cons z218 (ball_cons z219 (ball_cons z220 (ball_cons z221 (ball_cons z222 (ball_cons z223 (ball_cons z224 (ball_cons z225 (ball_cons z226 (ball_cons z227 (ball_cons z228 (ball_cons z229 (ball_cons z230 (ball_cons z231 (ball_cons z232 (ball_cons z233 (ball_cons z234 (ball_cons z235 (ball_cons z236 (ball_cons z237 (ball_cons z238 (ball_cons z239 (ball_cons z240 (ball_cons z241 (ball_cons z242 (ball_cons z243 (ball_cons z244 (ball_cons z245 (ball_cons z246 (ball_cons z247 (ball_cons z248 (ball_cons z249 (ball_cons z250 (ball_cons z251 (ball_cons z252 (ball_cons z253 (ball_cons z254 (ball_cons z255 (ball_cons z256 (ball_cons z257 (ball_cons z258 (ball_cons z259 (ball_cons z260 (ball_cons z261 (ball_cons z262 (ball_cons z263 (ball_cons z264 (ball_cons z265 (ball_cons z266 (ball_cons z267 (ball_cons z268 (ball_cons z269 (ball_cons z270 (ball_cons z271 (ball_cons z272 (ball_cons z273 (ball_cons z274 (ball_cons z275 (ball_cons z276 (ball_cons z277 (ball_cons z278 (ball_cons z279 (ball_cons z280 (ball_cons z281 (ball_cons z282 (ball_cons z283 (ball_cons z284 (ball_cons z285 (ball_cons z286 (ball_cons z287 (ball_cons z288 (ball_cons z289 (ball_cons z290 (ball_cons z291 (ball_cons z292 (ball_cons z293 (ball_cons z294 (ball_cons z295 (ball_cons z296 (ball_cons z297 (ball_cons z298 (ball_cons z299 (ball_cons z300 (ball_cons z301 (ball_cons z302 (ball_cons z303 (ball_cons z304 (ball_cons z305 (ball_cons z306 (ball_cons z307 (ball_cons z308 (ball_cons z309 (ball_cons z310 (ball_cons z311 (ball_cons z312 (ball_cons z313 (ball_cons z314 (ball_cons z315 (ball_cons z316 (ball_cons z317 (ball_cons z318 (ball_cons z319 (ball_cons z320 (ball_cons z321 (ball_cons z322 (ball_cons z323 (ball_cons z324 (ball_cons z325 (ball_cons z326 (ball_cons z327 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def blank : St := ⟨0,0,[]⟩

def noTwinRootAt (i : Nat) : St := noTwin005.roots.getD i blank

theorem noTwinRootCount : noTwin005.roots.length = 6 := by decide +kernel

def noTwinChildren (root : Nat) : List St :=
  kidsL noTwin005.mask noTwin005.pairMask noTwin005.guard 10 (noTwinRootAt root)

def noTwinChildClosed (state : St) : Bool :=
  !noptF noTwin005.mask noTwin005.target (noTwin005.mask ^^^ noTwin005.target)
    noTwin005.pairMask noTwin005.guard 10 state.ls state.pz state.ws

lemma noTwinAllSplit {α : Type*} (f : α → Bool) (xs : List α) (n : Nat)
    (first : (xs.take n).all f = true) (rest : (xs.drop n).all f = true) : xs.all f = true := by
  rw [← List.take_append_drop n xs, List.all_append, first, rest]
  rfl

lemma noTwinRootFromChildren (i : Nat) (goal : isGoalW noTwin005.target (noTwinRootAt i).ws = false)
    (h : (noTwinChildren i).all noTwinChildClosed = true) : noTwin005.closed (noTwinRootAt i) = true := by
  have all : [noTwinRootAt i].all noTwin005.closed = true := by
    exact expand_refute noTwin005.mask noTwin005.target (noTwin005.mask ^^^ noTwin005.target)
      noTwin005.pairMask noTwin005.guard 8 [noTwinRootAt i] (by simp [goal]) (by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact h)
  exact List.all_eq_true.mp all (noTwinRootAt i) (by simp)

lemma noTwinFromRoots {bans : List (List Nat)}
    (sound : ∀ b ∈ bans, Restricted.SubRefute b 0x1fffc1f 11)
    (r0 : Restricted.closeWith noTwin005 bans (noTwinRootAt 0) = true)
    (r1 : Restricted.closeWith noTwin005 bans (noTwinRootAt 1) = true)
    (r2 : Restricted.closeWith noTwin005 bans (noTwinRootAt 2) = true)
    (r3 : Restricted.closeWith noTwin005 bans (noTwinRootAt 3) = true)
    (r4 : Restricted.closeWith noTwin005 bans (noTwinRootAt 4) = true)
    (r5 : Restricted.closeWith noTwin005 bans (noTwinRootAt 5) = true) :
    Restricted.SubRefute stock1017 0x1fffc1f 11 := by
  apply Restricted.jobWith stock1017 noTwin005 bans (by decide +kernel) noTwin005Lanes sound
  apply List.all_eq_true.mpr
  intro state h
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  have eq : noTwinRootAt i = state := by
    rw [noTwinRootAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, he]
  rw [←eq]
  rw [noTwinRootCount] at hi
  interval_cases i
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5

lemma noTwinCloseOf {bans : List (List Nat)} {i : Nat}
    (h : noTwin005.closed (noTwinRootAt i) = true) :
    Restricted.closeWith noTwin005 bans (noTwinRootAt i) = true := by
  simp only [Restricted.closeWith, h, Bool.or_true]

private def forceWord (w : W) (k : W → Bool) : Bool :=
  match w with
  | ⟨tt,lo,hi,s0,s1,a,b,c⟩ =>
    st tt fun tt => st lo fun lo => st hi fun hi => st s0 fun s0 => st s1 fun s1 =>
    st a fun a => st b fun b => st c fun c => k ⟨tt,lo,hi,s0,s1,a,b,c⟩

private lemma forceWord_eq (w : W) (k : W → Bool) : forceWord w k = k w := by
  cases w
  simp only [forceWord, st_eq]

private def forceWords : List W → (List W → Bool) → Bool
  | [], k => k []
  | w :: ws, k => forceWord w (fun w => forceWords ws fun ws => k (w :: ws))

private lemma forceWords_eq (ws : List W) (k : List W → Bool) : forceWords ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih => simp only [forceWords, forceWord_eq, ih]

def forceState (s : St) (k : St → Bool) : Bool :=
  match s with
  | ⟨ls, pz, ws⟩ => st ls fun ls => st pz fun pz => forceWords ws fun ws => k ⟨ls,pz,ws⟩

lemma forceState_eq (s : St) (k : St → Bool) : forceState s k = k s := by
  cases s
  simp only [forceState, st_eq, forceWords_eq]

def scalarClosed (q : Nat) (s : St) : Bool :=
  !noptF 0x1fffc1f 0x16acc0f 0x953010 0x7ffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 q s.ls s.pz s.ws

lemma forceAll {L : List St} {k : St → Bool}
    (h : L.all (fun s => forceState s k) = true) : L.all k = true := by
  simpa only [forceState_eq] using h

def certSlice (L : List St) (off len : Nat) : List St := (L.drop off).take len

def SliceFacts (L : List St) (k : St → Bool) : Nat → List Nat → Prop
  | _, [] => True
  | off, len :: lengths =>
    (certSlice L off len).all k = true ∧ SliceFacts L k (off+len) lengths

lemma slicesClose (L : List St) (k : St → Bool) (off : Nat) (lengths : List Nat)
    (enough : L.length ≤ off + lengths.sum) (facts : SliceFacts L k off lengths) :
    (L.drop off).all k = true := by
  induction lengths generalizing off with
  | nil =>
    have hlen : (L.drop off).length = 0 := by
      simp only [List.sum_nil, Nat.add_zero] at enough
      simpa only [List.length_drop] using Nat.sub_eq_zero_of_le enough
    simp [List.eq_nil_of_length_eq_zero hlen]
  | cons len lengths ih =>
    obtain ⟨first, rest⟩ := facts
    have hs : L.length ≤ off + len + lengths.sum := by
      simpa only [List.sum_cons, Nat.add_assoc] using enough
    have tail := ih (off+len) hs rest
    have hj : (L.drop off).drop len = L.drop (off+len) := List.drop_drop
    rw [← List.take_append_drop len (L.drop off), List.all_append, hj, tail]
    simpa only [certSlice, Bool.and_true] using first

lemma slicesFromStart (L : List St) (k : St → Bool) (lengths : List Nat)
    (enough : L.length ≤ lengths.sum) (facts : SliceFacts L k 0 lengths) : L.all k = true :=
  slicesClose L k 0 lengths (by simpa only [Nat.zero_add] using enough) facts

def certChild (r i : Nat) : St := (noTwinChildren r).getD i ⟨0,0,[]⟩

def certGrand (r i : Nat) : List St :=
  kidsL noTwin005.mask noTwin005.pairMask noTwin005.guard 9 (certChild r i)

lemma certGrandClosed (r i : Nat)
    (goal : isGoalW noTwin005.target (certChild r i).ws = false)
    (children : (certGrand r i).all (scalarClosed 9) = true) :
    scalarClosed 10 (certChild r i) = true := by
  have h : [certChild r i].all (scalarClosed 10) = true := by
    apply expand_refute noTwin005.mask noTwin005.target (noTwin005.mask ^^^ noTwin005.target)
      noTwin005.pairMask noTwin005.guard 7 [certChild r i] (by simp [goal])
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact children
  exact List.all_eq_true.mp h (certChild r i) (by simp)

lemma certRootClosed (r : Nat) (goal : isGoalW noTwin005.target (noTwinRootAt r).ws = false)
    (children : (noTwinChildren r).all (scalarClosed 10) = true) :
    noTwin005.closed (noTwinRootAt r) = true :=
  noTwinRootFromChildren r goal children

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_0 : (certSlice (certGrand 2 6) 0 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_1 : (certSlice (certGrand 2 6) 2 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_2 : (certSlice (certGrand 2 6) 6 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_3 : (certSlice (certGrand 2 6) 7 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_4 : (certSlice (certGrand 2 6) 8 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_5 : (certSlice (certGrand 2 6) 9 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_6 : (certSlice (certGrand 2 6) 10 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_7 : (certSlice (certGrand 2 6) 15 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_8 : (certSlice (certGrand 2 6) 17 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_9 : (certSlice (certGrand 2 6) 23 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_10 : (certSlice (certGrand 2 6) 24 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_11 : (certSlice (certGrand 2 6) 27 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_12 : (certSlice (certGrand 2 6) 28 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_13 : (certSlice (certGrand 2 6) 32 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g6_14 : (certSlice (certGrand 2 6) 34 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2d6 : scalarClosed 10 (certChild 2 6) = true := by
  apply certGrandClosed 2 6 (by decide +kernel)
  exact slicesFromStart (certGrand 2 6) (scalarClosed 9) [2, 4, 1, 1, 1, 1, 5, 2, 6, 1, 3, 1, 4, 2, 5]
    (by decide +kernel) ⟨p2g6_0, p2g6_1, p2g6_2, p2g6_3, p2g6_4, p2g6_5, p2g6_6, p2g6_7, p2g6_8, p2g6_9, p2g6_10, p2g6_11, p2g6_12, p2g6_13, p2g6_14, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g7_0 : (certSlice (certGrand 2 7) 0 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g7_1 : (certSlice (certGrand 2 7) 2 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g7_2 : (certSlice (certGrand 2 7) 8 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g7_3 : (certSlice (certGrand 2 7) 13 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g7_4 : (certSlice (certGrand 2 7) 14 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g7_5 : (certSlice (certGrand 2 7) 18 8).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g7_6 : (certSlice (certGrand 2 7) 26 13).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2d7 : scalarClosed 10 (certChild 2 7) = true := by
  apply certGrandClosed 2 7 (by decide +kernel)
  exact slicesFromStart (certGrand 2 7) (scalarClosed 9) [2, 6, 5, 1, 4, 8, 13]
    (by decide +kernel) ⟨p2g7_0, p2g7_1, p2g7_2, p2g7_3, p2g7_4, p2g7_5, p2g7_6, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g8_0 : (certSlice (certGrand 2 8) 0 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g8_1 : (certSlice (certGrand 2 8) 4 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g8_2 : (certSlice (certGrand 2 8) 5 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g8_3 : (certSlice (certGrand 2 8) 9 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g8_4 : (certSlice (certGrand 2 8) 10 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g8_5 : (certSlice (certGrand 2 8) 13 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g8_6 : (certSlice (certGrand 2 8) 14 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g8_7 : (certSlice (certGrand 2 8) 15 10).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g8_8 : (certSlice (certGrand 2 8) 25 10).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g8_9 : (certSlice (certGrand 2 8) 35 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2d8 : scalarClosed 10 (certChild 2 8) = true := by
  apply certGrandClosed 2 8 (by decide +kernel)
  exact slicesFromStart (certGrand 2 8) (scalarClosed 9) [4, 1, 4, 1, 3, 1, 1, 10, 10, 2]
    (by decide +kernel) ⟨p2g8_0, p2g8_1, p2g8_2, p2g8_3, p2g8_4, p2g8_5, p2g8_6, p2g8_7, p2g8_8, p2g8_9, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g10_0 : (certSlice (certGrand 2 10) 0 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g10_1 : (certSlice (certGrand 2 10) 6 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g10_2 : (certSlice (certGrand 2 10) 7 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g10_3 : (certSlice (certGrand 2 10) 8 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g10_4 : (certSlice (certGrand 2 10) 9 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g10_5 : (certSlice (certGrand 2 10) 10 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g10_6 : (certSlice (certGrand 2 10) 15 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g10_7 : (certSlice (certGrand 2 10) 16 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g10_8 : (certSlice (certGrand 2 10) 21 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g10_9 : (certSlice (certGrand 2 10) 24 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g10_10 : (certSlice (certGrand 2 10) 25 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g10_11 : (certSlice (certGrand 2 10) 29 7).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2d10 : scalarClosed 10 (certChild 2 10) = true := by
  apply certGrandClosed 2 10 (by decide +kernel)
  exact slicesFromStart (certGrand 2 10) (scalarClosed 9) [6, 1, 1, 1, 1, 5, 1, 5, 3, 1, 4, 7]
    (by decide +kernel) ⟨p2g10_0, p2g10_1, p2g10_2, p2g10_3, p2g10_4, p2g10_5, p2g10_6, p2g10_7, p2g10_8, p2g10_9, p2g10_10, p2g10_11, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g12_0 : (certSlice (certGrand 2 12) 0 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g12_1 : (certSlice (certGrand 2 12) 4 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g12_2 : (certSlice (certGrand 2 12) 5 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g12_3 : (certSlice (certGrand 2 12) 10 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g12_4 : (certSlice (certGrand 2 12) 13 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g12_5 : (certSlice (certGrand 2 12) 14 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g12_6 : (certSlice (certGrand 2 12) 18 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g12_7 : (certSlice (certGrand 2 12) 21 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g12_8 : (certSlice (certGrand 2 12) 27 7).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2d12 : scalarClosed 10 (certChild 2 12) = true := by
  apply certGrandClosed 2 12 (by decide +kernel)
  exact slicesFromStart (certGrand 2 12) (scalarClosed 9) [4, 1, 5, 3, 1, 4, 3, 6, 7]
    (by decide +kernel) ⟨p2g12_0, p2g12_1, p2g12_2, p2g12_3, p2g12_4, p2g12_5, p2g12_6, p2g12_7, p2g12_8, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_0 : (certSlice (certGrand 2 20) 0 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_1 : (certSlice (certGrand 2 20) 2 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_2 : (certSlice (certGrand 2 20) 6 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_3 : (certSlice (certGrand 2 20) 9 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_4 : (certSlice (certGrand 2 20) 13 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_5 : (certSlice (certGrand 2 20) 15 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_6 : (certSlice (certGrand 2 20) 17 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_7 : (certSlice (certGrand 2 20) 18 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_8 : (certSlice (certGrand 2 20) 19 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_9 : (certSlice (certGrand 2 20) 20 8).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_10 : (certSlice (certGrand 2 20) 28 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_11 : (certSlice (certGrand 2 20) 31 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_12 : (certSlice (certGrand 2 20) 32 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2g20_13 : (certSlice (certGrand 2 20) 34 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2d20 : scalarClosed 10 (certChild 2 20) = true := by
  apply certGrandClosed 2 20 (by decide +kernel)
  exact slicesFromStart (certGrand 2 20) (scalarClosed 9) [2, 4, 3, 4, 2, 2, 1, 1, 1, 8, 3, 1, 2, 5]
    (by decide +kernel) ⟨p2g20_0, p2g20_1, p2g20_2, p2g20_3, p2g20_4, p2g20_5, p2g20_6, p2g20_7, p2g20_8, p2g20_9, p2g20_10, p2g20_11, p2g20_12, p2g20_13, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c0 : (certSlice (noTwinChildren 2) 0 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c1 : (certSlice (noTwinChildren 2) 1 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c2 : (certSlice (noTwinChildren 2) 2 4).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c3 : (certSlice (noTwinChildren 2) 6 1).all (scalarClosed 10) = true := by
  change [certChild 2 6].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p2d6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c4 : (certSlice (noTwinChildren 2) 7 1).all (scalarClosed 10) = true := by
  change [certChild 2 7].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p2d7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c5 : (certSlice (noTwinChildren 2) 8 1).all (scalarClosed 10) = true := by
  change [certChild 2 8].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p2d8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c6 : (certSlice (noTwinChildren 2) 9 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c7 : (certSlice (noTwinChildren 2) 10 1).all (scalarClosed 10) = true := by
  change [certChild 2 10].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p2d10]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c8 : (certSlice (noTwinChildren 2) 11 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c9 : (certSlice (noTwinChildren 2) 12 1).all (scalarClosed 10) = true := by
  change [certChild 2 12].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p2d12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c10 : (certSlice (noTwinChildren 2) 13 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c11 : (certSlice (noTwinChildren 2) 14 3).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c12 : (certSlice (noTwinChildren 2) 17 3).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c13 : (certSlice (noTwinChildren 2) 20 1).all (scalarClosed 10) = true := by
  change [certChild 2 20].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p2d20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c14 : (certSlice (noTwinChildren 2) 21 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c15 : (certSlice (noTwinChildren 2) 22 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c16 : (certSlice (noTwinChildren 2) 23 3).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c17 : (certSlice (noTwinChildren 2) 26 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c18 : (certSlice (noTwinChildren 2) 27 4).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c19 : (certSlice (noTwinChildren 2) 31 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c20 : (certSlice (noTwinChildren 2) 32 4).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c21 : (certSlice (noTwinChildren 2) 36 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c22 : (certSlice (noTwinChildren 2) 37 3).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c23 : (certSlice (noTwinChildren 2) 40 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c24 : (certSlice (noTwinChildren 2) 41 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c25 : (certSlice (noTwinChildren 2) 42 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c26 : (certSlice (noTwinChildren 2) 43 2).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c27 : (certSlice (noTwinChildren 2) 45 2).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c28 : (certSlice (noTwinChildren 2) 47 3).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c29 : (certSlice (noTwinChildren 2) 50 6).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c30 : (certSlice (noTwinChildren 2) 56 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p2c31 : (certSlice (noTwinChildren 2) 57 5).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noTwinRootClosed2 : noTwin005.closed (noTwinRootAt 2) = true := by
  apply certRootClosed 2 (by decide +kernel)
  exact slicesFromStart (noTwinChildren 2) (scalarClosed 10) [1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 1, 1, 1, 3, 1, 4, 1, 4, 1, 3, 1, 1, 1, 2, 2, 3, 6, 1, 5]
    (by decide +kernel) ⟨p2c0, p2c1, p2c2, p2c3, p2c4, p2c5, p2c6, p2c7, p2c8, p2c9, p2c10, p2c11, p2c12, p2c13, p2c14, p2c15, p2c16, p2c17, p2c18, p2c19, p2c20, p2c21, p2c22, p2c23, p2c24, p2c25, p2c26, p2c27, p2c28, p2c29, p2c30, p2c31, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_0 : (certSlice (certGrand 5 7) 0 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_1 : (certSlice (certGrand 5 7) 2 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_2 : (certSlice (certGrand 5 7) 7 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_3 : (certSlice (certGrand 5 7) 8 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_4 : (certSlice (certGrand 5 7) 9 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_5 : (certSlice (certGrand 5 7) 10 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_6 : (certSlice (certGrand 5 7) 12 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_7 : (certSlice (certGrand 5 7) 13 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_8 : (certSlice (certGrand 5 7) 16 7).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_9 : (certSlice (certGrand 5 7) 23 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_10 : (certSlice (certGrand 5 7) 25 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_11 : (certSlice (certGrand 5 7) 26 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_12 : (certSlice (certGrand 5 7) 28 8).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_13 : (certSlice (certGrand 5 7) 36 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_14 : (certSlice (certGrand 5 7) 40 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_15 : (certSlice (certGrand 5 7) 43 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_16 : (certSlice (certGrand 5 7) 44 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_17 : (certSlice (certGrand 5 7) 45 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_18 : (certSlice (certGrand 5 7) 49 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_19 : (certSlice (certGrand 5 7) 53 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_20 : (certSlice (certGrand 5 7) 59 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g7_21 : (certSlice (certGrand 5 7) 61 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5d7 : scalarClosed 10 (certChild 5 7) = true := by
  apply certGrandClosed 5 7 (by decide +kernel)
  exact slicesFromStart (certGrand 5 7) (scalarClosed 9) [2, 5, 1, 1, 1, 2, 1, 3, 7, 2, 1, 2, 8, 4, 3, 1, 1, 4, 4, 6, 2, 2]
    (by decide +kernel) ⟨p5g7_0, p5g7_1, p5g7_2, p5g7_3, p5g7_4, p5g7_5, p5g7_6, p5g7_7, p5g7_8, p5g7_9, p5g7_10, p5g7_11, p5g7_12, p5g7_13, p5g7_14, p5g7_15, p5g7_16, p5g7_17, p5g7_18, p5g7_19, p5g7_20, p5g7_21, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g8_0 : (certSlice (certGrand 5 8) 0 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g8_1 : (certSlice (certGrand 5 8) 4 8).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g8_2 : (certSlice (certGrand 5 8) 12 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g8_3 : (certSlice (certGrand 5 8) 15 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g8_4 : (certSlice (certGrand 5 8) 17 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g8_5 : (certSlice (certGrand 5 8) 20 8).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g8_6 : (certSlice (certGrand 5 8) 28 13).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g8_7 : (certSlice (certGrand 5 8) 41 14).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5d8 : scalarClosed 10 (certChild 5 8) = true := by
  apply certGrandClosed 5 8 (by decide +kernel)
  exact slicesFromStart (certGrand 5 8) (scalarClosed 9) [4, 8, 3, 2, 3, 8, 13, 14]
    (by decide +kernel) ⟨p5g8_0, p5g8_1, p5g8_2, p5g8_3, p5g8_4, p5g8_5, p5g8_6, p5g8_7, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g9_0 : (certSlice (certGrand 5 9) 0 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g9_1 : (certSlice (certGrand 5 9) 3 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g9_2 : (certSlice (certGrand 5 9) 5 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g9_3 : (certSlice (certGrand 5 9) 9 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g9_4 : (certSlice (certGrand 5 9) 11 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g9_5 : (certSlice (certGrand 5 9) 14 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g9_6 : (certSlice (certGrand 5 9) 16 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g9_7 : (certSlice (certGrand 5 9) 20 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g9_8 : (certSlice (certGrand 5 9) 26 23).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g9_9 : (certSlice (certGrand 5 9) 49 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5d9 : scalarClosed 10 (certChild 5 9) = true := by
  apply certGrandClosed 5 9 (by decide +kernel)
  exact slicesFromStart (certGrand 5 9) (scalarClosed 9) [3, 2, 4, 2, 3, 2, 4, 6, 23, 1]
    (by decide +kernel) ⟨p5g9_0, p5g9_1, p5g9_2, p5g9_3, p5g9_4, p5g9_5, p5g9_6, p5g9_7, p5g9_8, p5g9_9, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_0 : (certSlice (certGrand 5 12) 0 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_1 : (certSlice (certGrand 5 12) 6 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_2 : (certSlice (certGrand 5 12) 8 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_3 : (certSlice (certGrand 5 12) 9 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_4 : (certSlice (certGrand 5 12) 10 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_5 : (certSlice (certGrand 5 12) 12 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_6 : (certSlice (certGrand 5 12) 13 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_7 : (certSlice (certGrand 5 12) 16 7).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_8 : (certSlice (certGrand 5 12) 23 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_9 : (certSlice (certGrand 5 12) 24 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_10 : (certSlice (certGrand 5 12) 25 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_11 : (certSlice (certGrand 5 12) 27 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_12 : (certSlice (certGrand 5 12) 33 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_13 : (certSlice (certGrand 5 12) 39 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_14 : (certSlice (certGrand 5 12) 40 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_15 : (certSlice (certGrand 5 12) 41 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_16 : (certSlice (certGrand 5 12) 44 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_17 : (certSlice (certGrand 5 12) 47 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_18 : (certSlice (certGrand 5 12) 50 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_19 : (certSlice (certGrand 5 12) 55 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g12_20 : (certSlice (certGrand 5 12) 56 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5d12 : scalarClosed 10 (certChild 5 12) = true := by
  apply certGrandClosed 5 12 (by decide +kernel)
  exact slicesFromStart (certGrand 5 12) (scalarClosed 9) [6, 2, 1, 1, 2, 1, 3, 7, 1, 1, 2, 6, 6, 1, 1, 3, 3, 3, 5, 1, 3]
    (by decide +kernel) ⟨p5g12_0, p5g12_1, p5g12_2, p5g12_3, p5g12_4, p5g12_5, p5g12_6, p5g12_7, p5g12_8, p5g12_9, p5g12_10, p5g12_11, p5g12_12, p5g12_13, p5g12_14, p5g12_15, p5g12_16, p5g12_17, p5g12_18, p5g12_19, p5g12_20, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g13_0 : (certSlice (certGrand 5 13) 0 13).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g13_1 : (certSlice (certGrand 5 13) 13 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g13_2 : (certSlice (certGrand 5 13) 15 8).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g13_3 : (certSlice (certGrand 5 13) 23 7).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g13_4 : (certSlice (certGrand 5 13) 30 13).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g13_5 : (certSlice (certGrand 5 13) 43 7).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5d13 : scalarClosed 10 (certChild 5 13) = true := by
  apply certGrandClosed 5 13 (by decide +kernel)
  exact slicesFromStart (certGrand 5 13) (scalarClosed 9) [13, 2, 8, 7, 13, 7]
    (by decide +kernel) ⟨p5g13_0, p5g13_1, p5g13_2, p5g13_3, p5g13_4, p5g13_5, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g14_0 : (certSlice (certGrand 5 14) 0 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g14_1 : (certSlice (certGrand 5 14) 4 8).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g14_2 : (certSlice (certGrand 5 14) 12 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g14_3 : (certSlice (certGrand 5 14) 14 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g14_4 : (certSlice (certGrand 5 14) 16 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g14_5 : (certSlice (certGrand 5 14) 22 12).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g14_6 : (certSlice (certGrand 5 14) 34 13).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5d14 : scalarClosed 10 (certChild 5 14) = true := by
  apply certGrandClosed 5 14 (by decide +kernel)
  exact slicesFromStart (certGrand 5 14) (scalarClosed 9) [4, 8, 2, 2, 6, 12, 13]
    (by decide +kernel) ⟨p5g14_0, p5g14_1, p5g14_2, p5g14_3, p5g14_4, p5g14_5, p5g14_6, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g17_0 : (certSlice (certGrand 5 17) 0 7).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g17_1 : (certSlice (certGrand 5 17) 7 7).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g17_2 : (certSlice (certGrand 5 17) 14 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g17_3 : (certSlice (certGrand 5 17) 19 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g17_4 : (certSlice (certGrand 5 17) 24 15).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g17_5 : (certSlice (certGrand 5 17) 39 8).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5d17 : scalarClosed 10 (certChild 5 17) = true := by
  apply certGrandClosed 5 17 (by decide +kernel)
  exact slicesFromStart (certGrand 5 17) (scalarClosed 9) [7, 7, 5, 5, 15, 8]
    (by decide +kernel) ⟨p5g17_0, p5g17_1, p5g17_2, p5g17_3, p5g17_4, p5g17_5, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_0 : (certSlice (certGrand 5 28) 0 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_1 : (certSlice (certGrand 5 28) 2 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_2 : (certSlice (certGrand 5 28) 6 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_3 : (certSlice (certGrand 5 28) 10 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_4 : (certSlice (certGrand 5 28) 13 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_5 : (certSlice (certGrand 5 28) 18 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_6 : (certSlice (certGrand 5 28) 20 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_7 : (certSlice (certGrand 5 28) 21 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_8 : (certSlice (certGrand 5 28) 22 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_9 : (certSlice (certGrand 5 28) 23 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_10 : (certSlice (certGrand 5 28) 24 4).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_11 : (certSlice (certGrand 5 28) 28 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_12 : (certSlice (certGrand 5 28) 33 9).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_13 : (certSlice (certGrand 5 28) 42 1).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_14 : (certSlice (certGrand 5 28) 43 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_15 : (certSlice (certGrand 5 28) 46 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_16 : (certSlice (certGrand 5 28) 49 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_17 : (certSlice (certGrand 5 28) 51 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_18 : (certSlice (certGrand 5 28) 54 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g28_19 : (certSlice (certGrand 5 28) 60 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5d28 : scalarClosed 10 (certChild 5 28) = true := by
  apply certGrandClosed 5 28 (by decide +kernel)
  exact slicesFromStart (certGrand 5 28) (scalarClosed 9) [2, 4, 4, 3, 5, 2, 1, 1, 1, 1, 4, 5, 9, 1, 3, 3, 2, 3, 6, 2]
    (by decide +kernel) ⟨p5g28_0, p5g28_1, p5g28_2, p5g28_3, p5g28_4, p5g28_5, p5g28_6, p5g28_7, p5g28_8, p5g28_9, p5g28_10, p5g28_11, p5g28_12, p5g28_13, p5g28_14, p5g28_15, p5g28_16, p5g28_17, p5g28_18, p5g28_19, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g38_0 : (certSlice (certGrand 5 38) 0 8).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g38_1 : (certSlice (certGrand 5 38) 8 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g38_2 : (certSlice (certGrand 5 38) 14 10).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g38_3 : (certSlice (certGrand 5 38) 24 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g38_4 : (certSlice (certGrand 5 38) 30 8).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g38_5 : (certSlice (certGrand 5 38) 38 5).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g38_6 : (certSlice (certGrand 5 38) 43 6).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g38_7 : (certSlice (certGrand 5 38) 49 3).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5g38_8 : (certSlice (certGrand 5 38) 52 2).all (scalarClosed 9) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5d38 : scalarClosed 10 (certChild 5 38) = true := by
  apply certGrandClosed 5 38 (by decide +kernel)
  exact slicesFromStart (certGrand 5 38) (scalarClosed 9) [8, 6, 10, 6, 8, 5, 6, 3, 2]
    (by decide +kernel) ⟨p5g38_0, p5g38_1, p5g38_2, p5g38_3, p5g38_4, p5g38_5, p5g38_6, p5g38_7, p5g38_8, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c0 : (certSlice (noTwinChildren 5) 0 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c1 : (certSlice (noTwinChildren 5) 1 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c2 : (certSlice (noTwinChildren 5) 2 5).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c3 : (certSlice (noTwinChildren 5) 7 1).all (scalarClosed 10) = true := by
  change [certChild 5 7].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p5d7]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c4 : (certSlice (noTwinChildren 5) 8 1).all (scalarClosed 10) = true := by
  change [certChild 5 8].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p5d8]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c5 : (certSlice (noTwinChildren 5) 9 1).all (scalarClosed 10) = true := by
  change [certChild 5 9].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p5d9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c6 : (certSlice (noTwinChildren 5) 10 2).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c7 : (certSlice (noTwinChildren 5) 12 1).all (scalarClosed 10) = true := by
  change [certChild 5 12].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p5d12]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c8 : (certSlice (noTwinChildren 5) 13 1).all (scalarClosed 10) = true := by
  change [certChild 5 13].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p5d13]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c9 : (certSlice (noTwinChildren 5) 14 1).all (scalarClosed 10) = true := by
  change [certChild 5 14].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p5d14]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c10 : (certSlice (noTwinChildren 5) 15 2).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c11 : (certSlice (noTwinChildren 5) 17 1).all (scalarClosed 10) = true := by
  change [certChild 5 17].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p5d17]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c12 : (certSlice (noTwinChildren 5) 18 8).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c13 : (certSlice (noTwinChildren 5) 26 2).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c14 : (certSlice (noTwinChildren 5) 28 1).all (scalarClosed 10) = true := by
  change [certChild 5 28].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p5d28]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c15 : (certSlice (noTwinChildren 5) 29 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c16 : (certSlice (noTwinChildren 5) 30 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c17 : (certSlice (noTwinChildren 5) 31 5).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c18 : (certSlice (noTwinChildren 5) 36 2).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c19 : (certSlice (noTwinChildren 5) 38 1).all (scalarClosed 10) = true := by
  change [certChild 5 38].all (scalarClosed 10) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, p5d38]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c20 : (certSlice (noTwinChildren 5) 39 3).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c21 : (certSlice (noTwinChildren 5) 42 2).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c22 : (certSlice (noTwinChildren 5) 44 6).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c23 : (certSlice (noTwinChildren 5) 50 7).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c24 : (certSlice (noTwinChildren 5) 57 6).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c25 : (certSlice (noTwinChildren 5) 63 3).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c26 : (certSlice (noTwinChildren 5) 66 2).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c27 : (certSlice (noTwinChildren 5) 68 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c28 : (certSlice (noTwinChildren 5) 69 2).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c29 : (certSlice (noTwinChildren 5) 71 4).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c30 : (certSlice (noTwinChildren 5) 75 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c31 : (certSlice (noTwinChildren 5) 76 3).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c32 : (certSlice (noTwinChildren 5) 79 5).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c33 : (certSlice (noTwinChildren 5) 84 7).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c34 : (certSlice (noTwinChildren 5) 91 3).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c35 : (certSlice (noTwinChildren 5) 94 3).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p5c36 : (certSlice (noTwinChildren 5) 97 1).all (scalarClosed 10) = true := by
  apply forceAll
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noTwinRootClosed5 : noTwin005.closed (noTwinRootAt 5) = true := by
  apply certRootClosed 5 (by decide +kernel)
  exact slicesFromStart (noTwinChildren 5) (scalarClosed 10) [1, 1, 5, 1, 1, 1, 2, 1, 1, 1, 2, 1, 8, 2, 1, 1, 1, 5, 2, 1, 3, 2, 6, 7, 6, 3, 2, 1, 2, 4, 1, 3, 5, 7, 3, 3, 1]
    (by decide +kernel) ⟨p5c0, p5c1, p5c2, p5c3, p5c4, p5c5, p5c6, p5c7, p5c8, p5c9, p5c10, p5c11, p5c12, p5c13, p5c14, p5c15, p5c16, p5c17, p5c18, p5c19, p5c20, p5c21, p5c22, p5c23, p5c24, p5c25, p5c26, p5c27, p5c28, p5c29, p5c30, p5c31, p5c32, p5c33, p5c34, p5c35, p5c36, trivial⟩

end PEqualNP.Outside.V_meta_124005__k12.Grid

namespace PEqualNP.Outside.V_meta_124005__k12.NoTwin

open PEqualNP.Outside.V_meta_124005__k12.Grid

def bans : List (List Nat) := [Cover.bank0, Cover.bank1, Fixed3full.bank3, Cover.bank4]

lemma bansSound : ∀ b ∈ bans, Restricted.SubRefute b 0x1fffc1f 11 :=
  ball_cons Cover.stock0_impossible
    (ball_cons Cover.stock1_impossible (ball_cons Fixed3full.result3full (ball_cons Cover.stock4_impossible ball_nil)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludesOmittedTwin : Restricted.SubRefute stock1017 0x1fffc1f 11 :=
  noTwinFromRoots bansSound (by decide +kernel) (by decide +kernel)
    (noTwinCloseOf noTwinRootClosed2) (by decide +kernel) (by decide +kernel) (noTwinCloseOf noTwinRootClosed5)

end PEqualNP.Outside.V_meta_124005__k12.NoTwin

theorem PEqualNP.Outside.V_meta_124005__k12 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776879 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 23776879 (5 * i.val + j.val)) C →
  12 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124005__k12.Witness.upper, fun D hD _ hF => PEqualNP.Outside.V_meta_124005__k12.twin_lower PEqualNP.Outside.V_meta_124005__k12.full_lower (PEqualNP.Outside.V_meta_124005__k12.minor_omitted PEqualNP.Outside.V_meta_124005__k12.NoTwin.excludesOmittedTwin) D hD hF⟩
