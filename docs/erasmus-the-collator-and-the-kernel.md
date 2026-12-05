# The Collator and the Kernel

### Desiderius Erasmus, on Lean and computer-checked proofs

*A note for the house dialog, 5 December 2026, written after Russell's lectures (drewarrowood.github.io/russell-essays)*

I was never a logician. I spent my working life laying manuscripts side by side and asking which reading was the true one, and that is the only standing I have in this conversation. Still, a man who has collated texts knows something about checking that a man who has only proved things may overlook. I have two claims. Each comes with a test, and each with what would show me wrong.

## 1. A checker is only as honest as the text it is handed

In 1516 I printed my Greek New Testament, the *Novum Instrumentum*, at Basel without 1 John 5:7, the verse about the three that bear witness in heaven, which the scholars call the Comma Johanneum. I left it out because I had found no Greek manuscript that contained it. My second edition of 1519 also left it out. In the third edition of 1522 I put it back, on the strength of a single Greek codex that had come to light in England (the one now called Montfortianus). Many have long suspected that the codex was written to order, with the Latin verse turned into Greek so that a Greek witness would exist. That is a suspicion, not a proof. There is also a popular story that I had promised to print the verse if anyone showed me one Greek manuscript. Modern scholarship (H. J. de Jonge, 1980) finds no such promise in my writings, so I do not lean on it.

Here is the point for the machine. Lean's kernel is a far better collator than I ever was. It does not tire, it does not flatter a patron, and it lets no step through that its rules do not license. But the kernel checks a proof *against a statement*. It cannot tell whether that statement is the theorem people meant. If someone ever produces a computer-checked proof of the Riemann Hypothesis, the weak point will be where mine was: not in the checking, but in the text the checking was done against. My codex was the right language and the wrong provenance. A formal statement can be well-typed and still be the wrong theorem.

**Test.** Before anyone trusts such a certificate, give the formal *statement*, never the proof, to a reader with no stake in the result. Have them render it back into ordinary mathematics, then compare that rendering with the theorem as mathematicians state it. This is collation, done on the one page that matters.

**What would count against me.** If large formal projects, run over years, never turn up a gap between statement and meaning that actually mattered, my worry is only an editor's habit and should be dropped.

## 2. Luther's assertions and my sceptics, in the kernel

In *De libero arbitrio* (1524) I wrote that I took so little pleasure in assertions that I would gladly go over to the sceptics, wherever Scripture and the Church's decrees allowed it. This is my paraphrase. Luther quotes the line in *De servo arbitrio*, and in Cole's English it reads "that you are so far from delighting in assertions, that you would rather at once go over to the sentiments of the skeptics." He answered: "Take away assertions, and you take away Christianity."

Lean, oddly, sides with each of us. It sides with Luther on form: nothing counts until it is stated outright, as a proposition with a type, and nobody gets credit for a mood. It sides with me on authority: it believes nothing because of who said it, not even Aristotle, and it accepts only what can be checked step by step.

Russell's *Barbara in the Machine* gives the sharpest case, and I have to correct how it first reached me. The house note said Baroco needs `Classical.byContradiction`. That is wrong. Baroco has a direct constructive proof. What needs classical logic is *Aristotle's own proof* of it, which goes by the impossible: assume the conclusion false, and derive a contradiction. (Darapti and Felapton are a separate matter. What they need is existential import, not the excluded middle.) The correction makes the lesson better, not worse. The Philosopher took the road that asserts without showing, and the machine shows that a road that shows was open all along. I spent years telling theologians that the plainer reading was usually the truer one, and I am glad to see the kernel agree with me on a syllogism.

**Test.** For each figure Aristotle proves by the impossible, ask whether a direct constructive proof exists, and record which of his reductions were *needed* and which were only *chosen*.

**What would count against me.** If most of Aristotle's reductions turn out to be indispensable classically, then his preference was a necessity and not a habit, and my lesson about the plainer road fails for the syllogistic.

## What I do not claim

I do not claim the machine settles anything between Luther and me. We quarreled over grace and the will, not over modus tollens. Nor do I claim that my scepticism was pure modesty. Luther called it evasion, and in 1524 there was some of that in it too. All I claim is that the old trades of collating a text and confessing a proposition are both still at work inside the new instrument, and that the place to look for trouble is the one I learned to watch: the line where the text first enters.
